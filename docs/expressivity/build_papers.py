"""Assemble offline paper records and verify locators against the pinned sources."""
import json
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent.parent
LINK = re.compile(r'\[([^\]]+)\]\(([^)]+)\)')
ENV = re.compile(r'^\s*\\begin\{(definition|lemma|theorem|corollary|proposition|claim)\}', re.M)


def local(path):
    if not path.is_file():
        raise ValueError(f'Missing atlas source {path}')
    cache = REPO / '.cache/sources'
    if path.is_relative_to(cache):
        return '../../materials/' + path.relative_to(cache).as_posix()
    return Path(os.path.relpath(path, ROOT)).as_posix()


def declaration(key, paths, folder, aliases, include_body=False):
    filename, line = paths[key].split('#L')
    file = folder / filename
    name = aliases.get(key, key)
    lines = file.read_text().splitlines()[int(line)-1:]
    if not re.match(rf'(?:private )?theorem {re.escape(name)}\b', lines[0]):
        raise ValueError(f'{name} has moved from {filename}:{line}')
    signature = []
    for text in lines:
        # All reviewed declarations end their type with := or := by. Named
        # arguments and the values of let bindings are part of the type.
        end_type = re.search(r' :=(?: by)?\s*$', text)
        if end_type and not text.lstrip().startswith('let '):
            signature.append(text[:end_type.start()])
            break
        if include_body and ' := by ' in text:
            signature.append(text.split(' := by ', 1)[0])
            break
        if not text.strip():
            raise ValueError(f'Missing end of declaration {name}')
        signature.append(text)
    else:
        raise ValueError(f'Missing proof body for {name}')
    record = dict(name=name, href=f'{local(file)}#L{line}', signature='\n'.join(signature))
    if include_body or key in {'corollary_one_one', 'corollary_two_one', 'advice_language'}:
        # Include the checked source for the offline architecture grid.
        end = next(i for i, text in enumerate(lines[1:], 1) if text and not text[0].isspace())
        record['body'] = '\n'.join(lines[:end]).rstrip()
    return record


def audit_record(index_path, main_tex, claims):
    data = json.loads(index_path.read_text())
    if data.get('format') == 'source-map':
        from source_map import source_map
        return source_map(index_path, main_tex, claims)
    folder = index_path.parent
    audit = folder / 'RESULTS.md'
    markdown = audit.read_text()
    paths = dict(re.findall(r'^\[([^\]]+)\]: (\S+)', markdown, re.M))
    rows = {}
    for line in markdown.splitlines():
        if re.match(r'^\| (Lemma|Theorem|Corollary) ', line):
            name, claim, argument, lean = (s.strip() for s in line.strip('|').split('|'))
            rows[name.split(' (')[0]] = (name, claim, argument, lean)
    if list(rows) != [r['name'] for r in data['results']]:
        raise ValueError(f'{audit} and its result index disagree')

    tex = {}
    for i, source in enumerate(data.pop('sources')):
        file = main_tex.parent / source
        lines = file.read_text().splitlines()
        clean = '\n'.join(re.sub(r'(?<!\\)%.*', '', s) for s in lines)
        for match in ENV.finditer(clean):
            line = clean.count('\n', 0, match.start(1)) + 1
            end = clean.index(r'\end{' + match[1] + '}', match.end())
            tex[i, line] = (match[1], f'{local(file)}#L{line}', clean[match.start():end].strip()+'\n'+r'\end{'+match[1]+'}')

    def source(location, kind):
        actual, href, excerpt = tex.pop(tuple(location))
        if actual != kind:
            raise ValueError(f'Found {actual} instead of {kind} at {href}')
        return dict(href=href, excerpt=excerpt)

    declarations = {}
    aliases = data.pop('declarationAliases')
    for r in data['results']:
        name, claim, argument, lean = rows[r['name']]
        r.update(section=name.partition(' (')[2].rstrip(')'), claim=claim, argument=argument, lean=lean)
        r['source'] = source(r.pop('at'), r['name'].split()[0].lower())
        r['refs'] = list(dict.fromkeys(re.findall(r'\]\[([^\]]+)\]', argument+' '+lean)))
        for ref in r['refs']:
            declarations[ref] = declaration(ref, paths, folder, aliases)
        if not r['refs'] or any(k not in r['refs'] for k in r.get('correction', [])):
            raise ValueError(f'Missing Lean evidence for {name}')
        if r['verdict'] not in ('counterexample', 'proved') or any(k not in claims for k in r.get('claims', [])):
            raise ValueError(f'Invalid result status or atlas claim for {name}')
    data['definitions'] = [dict(name=name, summary=summary, source=source(at, 'definition'))
                           for at, name, summary in data['definitions']]
    if tex:
        raise ValueError(f'Unindexed TeX statements: {list(tex)}')
    nodes = data['results'] + data['constructions']
    ids = {r['id'] for r in nodes}
    if len(ids) != len(nodes):
        raise ValueError('Duplicate map node ID')
    for a, b, kind in data['edges']:
        if a not in ids or b not in ids or kind not in ('uses', 'reuse', 'disputed', 'alternative'):
            raise ValueError(f'Invalid dependency {a}, {b}, {kind}')
    for c in data['constructions']:
        if any(ref not in declarations for ref in c['refs']):
            raise ValueError(f'Missing construction evidence for {c["id"]}')
    for r in data['results']:
        if 'alternative' in r and [r['alternative'], r['id'], 'alternative'] not in data['edges']:
            raise ValueError(f'Missing alternative proof edge for {r["id"]}')
    build = re.search(r'^On (\d{4}-\d{2}-\d{2}) (.+?)(?=\n\n)', markdown, re.S | re.M)
    data.update(declarations=declarations, audit=local(audit), buildDate=build[1],
                buildRecord=' '.join(build[2].split()), artifacts={ext:local(folder/f'proof-map.{ext}') for ext in ('pdf','png','tex')})
    return data


def papers_bundle(evidence):
    indexes = {p.parent.name.split('-')[0]:p for p in (REPO/'lean/Papers').glob('*/paper-index.json')}
    papers = {}
    for path in sorted((REPO/'catalog/papers').glob('*.json')):
        record = json.loads(path.read_text())
        if not record.get('viewer'):
            continue
        number, version = record['id'], record['version']
        label = number + ' · ' + record['title']
        record_url = record['recordUrl']
        arxiv = record_url.startswith('https://arxiv.org/abs/')
        key = 'p'+number
        ref = evidence['references'][key]
        heading, separator, citation = ref.partition('.** ')
        if not separator or heading != '**'+label or f'({record_url})' not in ref:
            raise ValueError(f'Cannot match pinned bibliography entry {key}')
        # Initials such as "Noah A. Smith" belong to the author list.
        authors = re.split(r'(?<!\b[A-Z])\. ', citation, maxsplit=1)[0]
        claims = [cid for cid,c in evidence['claims'].items() if not cid.startswith('new-') and f'REFERENCES.md#{key})' in c['citation']]
        paper = dict(number=number, title=label.split(' · ', 1)[1], authors=authors, version=version,
                     pdf=record['pdf'], sourceUrl=record.get('sourceUrl'),
                     tex=('../../materials/'+record['archiveStem']+'/'+record['mainTex']) if 'mainTex' in record else None,
                     recordUrl=record_url, versionLabel=('arXiv:' if arxiv else '')+version,
                     edition=record['edition'], claims=claims)
        if number in indexes:
            paper['audit'] = audit_record(indexes.pop(number), REPO/'.cache/sources'/record['archiveStem']/next(iter(record['auditSources'])), evidence['claims'])
        papers[number] = paper
    if indexes:
        raise ValueError(f'Audits without materials: {list(indexes)}')
    return papers
