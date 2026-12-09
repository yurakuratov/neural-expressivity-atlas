"""Load the public catalog and validate links before rendering or auditing it."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r'[\w«».-]+')
GROUPS = ('papers', 'setups', 'tasks', 'results', 'gaps')


def load():
    groups = {}
    for group in GROUPS:
        records = {}
        for path in sorted((ROOT / 'catalog' / group).glob('*.json')):
            row = json.loads(path.read_text())
            key = row['id']
            if key != path.stem or not re.fullmatch('[a-z0-9-]+', key):
                raise ValueError(f'Invalid catalog ID in {path}')
            records[key] = row
        groups[group] = records
    for r in groups['results'].values():
        for field, group in [('uses','results'), ('tasks','tasks'), ('setups','setups')]:
            for key in r[field]:
                if key not in groups[group]:
                    raise ValueError(f"{r['id']} references missing {field} entry {key}")
        if r.get('paper') and r['paper'] not in groups['papers']:
            raise ValueError(f"Unknown paper in {r['id']}")
        if r['kind'] not in ('Simulation','Construction','Separation','Counterexample'):
            raise ValueError(f"Unknown result kind in {r['id']}")
        if not NAME.fullmatch(r['module']) or not NAME.fullmatch(r['declaration']):
            raise ValueError(f"Invalid Lean import or declaration in {r['id']}")
        location(r)
    for g in groups['gaps'].values():
        for field in ('setup','task'):
            if g[field] not in groups[field+'s']:
                raise ValueError(f"Unknown {field} in {g['id']}")
    return groups


def location(r):
    # Quoted module components may contain dots (e.g. an arXiv identifier).
    components = re.findall(r'«([^»]+)»|([^.]+)', r['module'])
    file = Path('lean', *(a or b for a,b in components)).with_suffix('.lean')
    short = r['declaration'].rsplit('.',1)[-1]
    hits = [i for i,s in enumerate((ROOT/file).read_text().splitlines(),1)
            if re.match(r'^theorem '+re.escape(short)+r'\b',s)]
    if len(hits) != 1:
        raise ValueError(f"Expected one theorem {short} in {file}")
    return file, hits[0]
