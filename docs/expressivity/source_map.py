"""Build an offline inventory and its standalone TikZ map from one paper index."""
import json
import os
import re
import shutil
import subprocess
import tempfile
from datetime import date
from pathlib import Path

from build_papers import REPO, declaration, local

ENVS = r'definition|proposition|restatable|lemma|lemcorollary|corollary'
STATUS = {'pending': 'Awaiting Lean', 'partial': 'Partial proof', 'proved': 'Lean checked',
          'counterexample': 'Checked counterexample', 'obstruction': 'Checked proof issue', 'literature': 'Literature prerequisite'}


def source_map(index, main, claims):
    data = json.loads(index.read_text())
    folder = index.parent
    sources = [main.parent / name for name in data['sources']]
    lines = [[s.partition('%')[0].strip() for s in file.read_text().splitlines()] for file in sources]
    indexed = {(i, j) for i, src in enumerate(lines) for j, s in enumerate(src, 1)
               if re.match(r'\\begin\{(' + ENVS + r')\}', s)}

    def passage(at, statement=False):
        i, line, *end = at
        if not (0 <= i < len(lines) and 1 <= line <= len(lines[i])):
            raise ValueError(f'Invalid source position {at}')
        src = lines[i]
        first = src[line-1]
        if not first:
            raise ValueError(f'Empty source passage at {at}')
        excerpt = [first]
        if end:
            if statement or len(end) != 1 or not line <= end[0] <= len(src):
                raise ValueError(f'Invalid passage range {at}')
            excerpt.extend(s for s in src[line:end[0]] if s)
        if statement:
            indexed.remove(tuple(at))
            env = re.match(r'\\begin\{([^}]+)\}', first)[1]
            for s in src[line:]:
                if s:
                    excerpt.append(s)
                if r'\end{' + env + '}' in s:
                    break
            else:
                raise ValueError(f'Unclosed statement at {at}')
        return dict(href=f'{local(sources[i])}#L{line}', excerpt='\n'.join(excerpt))

    render(folder, only_changed=True)
    version = (REPO/'lean-toolchain').read_text().strip().removeprefix('leanprover/lean4:v')
    data['declarations'] = {}
    for key, file in data['proofs'].items():
        hits = [i for i, line in enumerate((folder/file).read_text().splitlines(), 1)
                if line.startswith('theorem '+key+' ') or line.startswith('theorem '+key+'\n') or line == 'theorem '+key]
        if len(hits) != 1:
            raise ValueError(f'Expected one declaration for {key} in {file}')
        proof = declaration(key, {key:f'{file}#L{hits[0]}'}, folder, {}, include_body=True)

        proof['build'] = f'Main · Lean {version}'
        data['declarations'][key] = proof

    nodes = data['results'] + data['constructions']
    ids = {n['id'] for n in nodes}
    if len(ids) != len(nodes):
        raise ValueError('Duplicate node ID')
    for node in nodes:
        state = node.get('verdict',node.get('status'))
        if state not in STATUS or bool(node['refs']) != (state in ('proved','partial','counterexample','obstruction')):
            raise ValueError(f'Inconsistent proof status for {node["id"]}')
        if set(node['refs']) - data['declarations'].keys() or set(node.get('claims',[])) - claims.keys():
            raise ValueError(f'Unknown proof or claim for {node["id"]}')
        if 'analysisFile' in node:
            note = folder / node['analysisFile']
            if not note.is_file():
                raise ValueError(f'Missing analysis {note}')
            node.setdefault('links', []).append(['Counterexample and local running times', local(note)])
        node['source'] = passage(node['at'], 'verdict' in node)
        node['passages'] = [passage(at) for at in node.get('also', [])]
        for direction in node.get('directions', []):
            if direction['proof'] not in node['refs']:
                raise ValueError(f"Unknown direction proof {direction['proof']}")
            direction['source'] = passage(direction['at'])
        node.setdefault('lean', STATUS[state])
        node.setdefault('section', '')
    for d in data['definitions']:
        d['source'] = passage(d['at'], True)
    if indexed:
        raise ValueError(f'Missing statements at {indexed}')
    data['edges'] = []
    data['edgeSources'] = {}
    for edge in data['dependencies']:
        a,b,kind = edge['start'],edge['end'],edge['kind']
        if a not in ids or b not in ids or kind not in ('uses','reuse','disputed','alternative'):
            raise ValueError(f'Invalid edge {edge}')
        data['edges'].append([a,b,kind])
        if kind == 'alternative':
            proof = data['declarations'][edge['proof']]
            data['edgeSources'][a+'/'+b] = dict(href=proof['href'],label=edge.get('label','Lean proof'))
        else:
            data['edgeSources'][a+'/'+b] = passage(edge['at'])
    data['artifacts'] = {ext:local(folder/f'proof-map.{ext}') for ext in ('pdf','png','tex')}
    write_audit(folder, data, sources)
    data['audit'] = local(folder/'RESULTS.md')
    return data


def write_audit(folder, data, sources):
    results = data['results']
    totals = {s: sum(n['verdict'] == s for n in results) for s in STATUS}
    checked = totals['proved'] + totals['counterexample']
    viewer = '../../../docs/expressivity/papers.html#paper=13'
    lines = [
        '# Saturated Transformers are Constant-Depth Threshold Circuits', '',
        f'[Paper page]({viewer}) · [Interactive proof map]({viewer}&section=map) · '
        '[PDF](proof-map.pdf) · [PNG](proof-map.png) · [TikZ](proof-map.tex)', '',
        f"All {len(results)} numbered results and {len(data['definitions'])} definitions in arXiv:2106.16213v3 "
        f"have source records. Lean settles **{checked}/{len(results)}** numbered statements under the "
        f"interpretations below. {totals['proved']} have positive proofs. Statement counterexamples cover "
        f"{totals['counterexample']} numbered results. Partial results: {totals['partial']}.", '',
        '| Published result | Lean evidence | Scope |', '|---|---|---|']
    for n in results:
        i, line = n['at']
        source = f'https://yurakuratov.github.io/neural-expressivity-atlas/source-13.html?file={sources[i].name}#L{line}'
        links = []
        for key in n['refs']:
            decl = data['declarations'][key]
            anchor = decl['href'].rsplit('#',1)[1]
            links.append(f"[{key}]({data['proofs'][key]}#{anchor})")
        if 'analysisFile' in n:
            links.insert(0, f"[Counterexample and local running times]({n['analysisFile']})")
        lines.append(f"| [{n['name']}]({source}) · [{n['title']}]({viewer}&item={n['id']}) "
                     f"| {STATUS[n['verdict']]}. {' · '.join(links)} | {n['lean']} |")
    lines += ['', '## Theorem 2 by containment direction', '',
              'The map shows the two datatypes of the same published theorem side by side. '
              'Both cases below use a quadratic time budget on each local input of m bits.', '']
    for n in [*results, *data['constructions']]:
        for direction in n.get('directions', []):
            key = direction['proof']
            anchor = data['declarations'][key]['href'].rsplit('#', 1)[1]
            lines.append(f"- **{n.get('mapLabel', n['name'])} · {n['mapScope']} · {direction['mapRelation']}**. "
                         f"{direction['text']} [{direction['mapVerdict'].capitalize()} in Lean]({data['proofs'][key]}#{anchor})")
    lines += ['', '## Verification', '', data['buildDate'] + '. ' + data['buildRecord'], '',
              'Run from the repository root.', '',
              '```sh', 'lake build',
              'python3 scripts/build_site.py', 'node docs/expressivity/check_evidence.cjs', '```', '',
              'The [paper index](paper-index.json) supplies status, declaration names, dependencies, '
              'source locations and map coordinates. The catalog generator updates this audit and the offline map. '
              'The initial published-argument map opened with 0/10 results checked.', '']
    (folder/'RESULTS.md').write_text('\n'.join(lines))


def tex(s):
    return (s.replace('&',r'\&').replace('⁰',r'$^0$').replace('₀',r'$_0$').replace('ⁿ',r'$^n$')
            .replace('ℚ',r'$\mathbb{Q}$').replace('²',r'$^2$').replace('⊆',r'$\subseteq$'))


def render(folder, only_changed=False):
    d = json.loads((folder/'paper-index.json').read_text())
    nodes = d['results'] + d['constructions']
    style = {'uses':'link','reuse':'reuse','disputed':'gap','alternative':'lean'}
    width,height = d['mapSize']
    out = [Path(__file__).with_name('paper-map-preamble.tex').read_text(),
           rf'\path[use as bounding box] (0,0) rectangle ({width},{height});',
           r'\putat{.8}{.91}{\sz{24}{26}\bfseries Saturated Transformers \enspace{\color{linec}\textbar}\enspace Proof dependencies}',
           r'\node[anchor=east,inner sep=0,align=right,text=slate] at (27.2,.95) '
           r'{Merrill, Sabharwal \& Smith \enspace arXiv:2106.16213v3\\Lean proof status \enspace '
           + date.fromisoformat(d['buildDate']).strftime('%-d %B %Y') + '};',
           r'\putat{.8}{1.79}{\sz{12}{14}Arrows point to the proof that uses each result.}',
           r'\putat{10.35}{1.79}{\sz{12}{14}\verified\ Proved in Lean under the stated assumptions}',
           r'\putat{21.1}{1.79}{\sz{12}{14}{\color{issue}$\boldsymbol{\times}$} Checked issue}']
    for x,key,label in [(.8,'link','Paper dependency'),(6.62,'reuse','Paper reuses a construction'),
                        (14.15,'gap','Disputed paper dependency'),(22.1,'lean','Alternative Lean proof')]:
        out.append(rf'\draw[{key}] ({x},2.61)--({x+1.1:.2f},2.61); \putat{{{x+1.27:.2f}}}{{2.61}}{{{label}}}')
    for y,label,location in d['bands']:
        out.append(rf'\heading{{{y}}}{{{tex(label)}}}{{{tex(location)}}}')
    repairs = {e['start'] for e in d['dependencies'] if e['kind']=='alternative'}
    for n in nodes:
        x,y = n['box'][:2]
        state = n.get('verdict',n.get('status'))
        title = tex(n.get('mapLabel', n['name']))
        caption = tex(n['title'])
        if n.get('directions'):
            fill,ink = 'paperbg','ink'
            title += r'\\{\sz{10.5}{12}' + tex(n['mapScope']) + '}'
            marks = {'proved': r'\verified', 'counterexample': r'{\color{issue}$\boldsymbol{\times}$}'}
            caption = r'\\'.join(r'\mbox{\sz{10.2}{11.2}' + marks[d['mapVerdict']] + r'\ ' + tex(d['mapRelation'])
                                  + r' \enspace ' + d['mapVerdict'] + '}' for d in n['directions'])
        elif state == 'proved':
            fill,ink = ('altbg','alt') if n['id'] in repairs and 'verdict' not in n else ('paperbg','ink')
            title = r'\verified\ ' + title
        elif state in ('counterexample','obstruction'):
            fill,ink = 'issuebg','issue'
            title = r'$\boldsymbol{\times}$ ' + title
        else:
            fill,ink = 'paperbg','slate'
            caption += r'\\{\itshape ' + STATUS[state] + '}'
        out.append(rf'\entry{{{n["id"]}}}{{{x}}}{{{y}}}{{{fill}}}{{{ink}}}{{{title}}}{{{caption}}}')
    for e in d['dependencies']:
        start,end = e['start'],e['end']
        points = [f'({start})', *(f'({x},{y})' for x,y in e['via'])]
        if 'endSide' in e:
            # A separate port for each incoming arrow keeps their heads distinguishable.
            x,y = e['via'][-1]
            points.append(f'({x},{y} |- {end}.{e["endSide"]})')
        else:
            points.append(f'({end})')
        out.append(rf'\draw[{style[e["kind"]]}] ' + ' -- '.join(points) + ';')
    for x,y,title,lines in d['mapNotes']:
        body = r'\\'.join([r'{\bfseries '+tex(title)+'}', *map(tex,lines)])
        out.append(rf'\putat{{{x}}}{{{y}}}{{{body}}}')
    counts = {s: sum(r['verdict']==s for r in d['results']) for s in STATUS}
    footer = (f"{counts['proved']} proved" + rf" \enspace $\cdot$ \enspace {counts['counterexample']} with a checked counterexample"
              + rf" \enspace $\cdot$ \enspace {counts['partial']} partial")
    out.extend([r'\draw[linec] (.8,24.0)--(27.2,24.0);',
                r'\putat{.8}{24.62}{\color{slate}Numbered results \enspace ' + footer + '}',
                r'\node[anchor=east,inner sep=0,text=slate] at (27.2,24.62) {Proofs and assumptions linked in \texttt{RESULTS.md}};',
                r'\end{tikzpicture}',r'\end{document}'])
    content = '\n'.join(out)+'\n'
    target = folder/'proof-map.tex'
    if only_changed and target.exists() and target.read_text() == content and all(
            (folder/f'proof-map.{ext}').is_file() for ext in ('pdf','png')):
        return
    with tempfile.TemporaryDirectory() as build:
        (Path(build)/target.name).write_text(content)
        subprocess.run(['pdflatex','-halt-on-error','-interaction=batchmode',target.name],cwd=build,check=True)
        subprocess.run(['pdftoppm','-r','145','-png','-singlefile','proof-map.pdf','proof-map'],cwd=build,check=True)
        for ext in ('pdf','png','tex'):
            name = 'proof-map.' + ext
            shutil.copyfile(Path(build)/name,folder/name)


if __name__=='__main__':
    import sys
    render(Path(sys.argv[1]).resolve())
