"""Refresh the offline evidence bundle from this directory's Markdown tables."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ANCHOR = re.compile(r'<a id="([^"]+)"></a>')
LINK = re.compile(r'\[([^\]]+)\]\(([^)]+)\)')


def table_rows(text):
    for line in text.splitlines():
        if line.startswith('## '):
            section = line[3:]
        elif line.startswith('| '):
            yield section, [col.strip() for col in line.strip('|').split('|')]


def transformer_architectures():
    catalog = ROOT.parents[1] / 'catalog'
    records = json.loads((catalog / 'transformer-architectures.json').read_text())
    options = records['options']
    result = dict(options=options, families={}, variants={},
                  pending=dict(value='not yet indexed', text='Not yet indexed'))
    for review in records['reviews']:
        paper = json.loads((catalog / 'papers' / (review['paper']+'.json')).read_text())
        value = review['value']
        label = 'Unspecified by source' if value == 'unspecified by source' else options[value]['label']
        title = label if value == 'unspecified by source' else f'{label} ({value})'
        locator = f"{review['file']}:{review['line']}"
        source = f"{paper['version']} · {locator}"
        snippet = review['wording']
        if not snippet.strip() or review['line'] < 1:
            raise ValueError(f'Missing Architecture source at {source}')
        for folder in (ROOT.parents[1]/'.cache/sources', ROOT.parents[1]/'materials'):
            path = folder / paper['archiveStem'] / review['file']
            if path.exists():
                lines = path.read_text().splitlines()
                if snippet not in lines[review['line']-1]:
                    raise ValueError(f'Architecture quotation differs from {source}')
                break
        record = dict(value=value, wording=snippet, source=source, url=paper['recordUrl'],
                      citation=f"[Paper {paper['id']}](REFERENCES.md#p{paper['id']}) · {source}",
                      text=f'{title} · “{snippet}” · {source}')
        if review.get('note'):
            record['text'] += ' · '+review['note']
        for scope in ('families', 'variants'):
            for key in review.get(scope, []):
                if key in result[scope]:
                    raise ValueError(f'Duplicate Architecture review for {key}')
                result[scope][key] = record
    return result


def bundle():
    records = (ROOT / 'README.md').read_text()
    definitions = dict(re.findall(r'^\[([^\]]+)\]: (\S+)', records, re.M))
    records = re.sub(r'\[([^\]]+)\]\[([^\]]+)\]',
                     lambda m: f'[{m[1]}]({definitions[m[2]]})', records)
    claims, models, references, gaps = {}, {}, {}, {}
    for section, cols in table_rows(records):
        anchor = ANCHOR.match(cols[0])
        if section == 'Research gaps' and len(cols) == 3 and cols[0] not in ('Question and starting evidence', '---'):
            key = anchor[1] if anchor else ('g-mask' if 'mask conversion' in cols[0] else 'g-monoid')
            gaps[key] = [ANCHOR.sub('', cols[0]), *cols[1:]]
        elif anchor:
            key = anchor[1]
            if len(cols) == 5:
                claim, source = cols[1].rsplit(' [', 1)
                cols[1:2] = [claim, '[' + source]
            label, model = ANCHOR.sub('', cols[0]).rsplit(' · ', 1)
            claims[key] = dict(label=label, model=LINK.search(model)[2].split('#')[1],
                               statement=cols[1], citation=cols[2], audit=cols[3],
                               lean=cols[4], next=cols[5])
    for section, cols in table_rows((ROOT / 'MODELS.md').read_text()):
        anchor = ANCHOR.match(cols[0])
        if anchor:
            name = ANCHOR.sub('', cols[0])
            labels = (['Attention and mask', 'Position and input', 'Architecture and readout']
                      if len(cols) == 4 else ['Update and state', 'Numerical regime and readout'])
            if section == 'Additional model definitions':
                labels = ['Architecture', 'Resources and readout']
            models[anchor[1]] = dict(name=name, fields=dict(zip(labels, cols[1:])))
        elif section in ('Precision and arithmetic', 'Feedback and inference-time resources') and cols[0].startswith('T'):
            ids = re.split(r', | / ', cols[0].lower().replace('t01 variants','t01, t01-eval, t01-general'))
            for key in ids:
                key = 't-yg' if key.startswith('t-yg-') else key
                labels = (['Weights and activations','Arithmetic'] if section.startswith('Precision')
                          else ['Feedback item','Step budget and history'])
                models[key]['fields'].update(zip(labels, cols[1:]))
    bibliography = (ROOT / 'REFERENCES.md').read_text()
    for line in bibliography.splitlines():
        anchor = ANCHOR.match(line)
        if anchor:
            references[anchor[1]] = ANCHOR.sub('', line)
    field_dictionary = {}
    for group, cols in table_rows((ROOT / 'FIELDS.md').read_text()):
        key, label, unit, applies = cols
        if key in ('ID', '---'):
            continue
        if key in field_dictionary:
            raise ValueError(f'Duplicate field {key}')
        field_dictionary[key] = dict(group=group, label=label, unit=unit, applies=applies.split())
    survey_prose = {}
    for group, cols in table_rows((ROOT / 'STROBL-PROSE.md').read_text()):
        if cols[0] not in ('Survey passage', '---'):
            passage, assessment, sources = cols
            survey_prose.setdefault(group, []).append(dict(
                passage=LINK.findall(passage)[0], assessment=assessment, sources=LINK.findall(sources)))
    return dict(transformerArchitectures=transformer_architectures(), surveyProse=survey_prose, fieldDictionary=field_dictionary, claims=claims, models=models, references=references, gaps=gaps,
                searchScope=bibliography.split('## Search scope', 1)[1].strip())


if __name__ == '__main__':
    from build_papers import declaration, papers_bundle
    from build_global_map import build_global_map

    data = bundle()
    data['researchProofs'] = {}
    for key, claim in data['claims'].items():
        if key.startswith('new-'):
            for name, href in LINK.findall(claim['lean']):
                folder, locator = href.rsplit('/', 1)
                data['researchProofs'][name] = declaration(
                    name, {name: locator}, ROOT / folder, {}, include_body=True)
    papers = papers_bundle(data)
    build_global_map()
    (ROOT / 'paper-data.js').write_text('// Generated by build_catalog.py from the paper inventories.\n'
        + 'const papers = ' + json.dumps(papers, indent=2, ensure_ascii=False) + ';\n')
    (ROOT / 'evidence.js').write_text('// Generated by build_catalog.py from the Markdown atlas.\n'
        + 'const evidence = ' + json.dumps(data, indent=2, ensure_ascii=False) + ';\n')
