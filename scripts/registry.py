"""Load the public catalog and validate links before rendering or auditing it."""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r'[\w«».-]+')
GROUPS = ('papers', 'setups', 'tasks', 'results', 'gaps')


def load(catalog=ROOT / 'catalog'):
    groups = {}
    for group in GROUPS:
        records = {}
        for path in sorted((catalog / group).glob('*.json')):
            row = json.loads(path.read_text())
            key = row['id']
            if key != path.stem or not re.fullmatch('[a-z0-9-]+', key):
                raise ValueError(f'Invalid catalog ID in {path}')
            records[key] = row
        groups[group] = records
    contracts = json.loads((catalog / 'contracts.json').read_text())
    for r in groups['results'].values():
        for field, group in [('uses','results'), ('tasks','tasks'), ('setups','setups')]:
            for key in r[field]:
                if key not in groups[group]:
                    raise ValueError(f"{r['id']} references missing {field} entry {key}")
        if r.get('paper') and r['paper'] not in groups['papers']:
            raise ValueError(f"Unknown paper in {r['id']}")
        if r['kind'] not in ('Simulation','Construction','Separation','Exclusion','Counterexample'):
            raise ValueError(f"Unknown result kind in {r['id']}")
        if r.get('origin') not in ('atlas', 'literature'):
            raise ValueError(f"Missing claim origin in {r['id']}")
        if r['origin'] == 'literature' and not r.get('paper'):
            raise ValueError(f"Missing published source in {r['id']}")
        if r.get('paper') and (not r.get('locator') or not groups['papers'][r['paper']].get('version')):
            raise ValueError(f"Missing versioned locator in {r['id']}")
        if not all(r.get(k) for k in ('claim', 'correspondence', 'authors')):
            raise ValueError(f"Incomplete statement or credit in {r['id']}")
        if r['kind'] == 'Simulation':
            ends = r.get('endpoints', {})
            if set(ends) != {'source', 'target'} or set(ends.values()) != set(r['setups']):
                raise ValueError(f"Missing simulation endpoints in {r['id']}")
        if 'derivation' in r and (not isinstance(r['derivation'],list) or not r['derivation']
                                  or not all(isinstance(step,str) and step.strip() for step in r['derivation'])
                                  or not r['uses']):
            raise ValueError(f"Derived claim requires steps and supporting results in {r['id']}")
        if 'contract' in r:
            expected_contract(r, contracts, groups)
        if 'module' in r or 'declaration' in r:
            if 'contract' not in r:
                raise ValueError(f"Missing Lean setup contract in {r['id']}")
            if not all(NAME.fullmatch(r.get(k,'')) for k in ('module','declaration')):
                raise ValueError(f"Incomplete Lean evidence in {r['id']}")
            location(r)
        elif r['origin'] != 'literature' and not r.get('derivation'):
            raise ValueError(f"Atlas result requires a declaration in {r['id']}")
        review = r.get('review')
        if review and (not all(review.get(k) for k in ('verdict','reviewer','version')) or
                       review['version'] != groups['papers'][r['paper']]['version']):
            raise ValueError(f"Incomplete or stale source review in {r['id']}")
    for g in groups['gaps'].values():
        status = g.get('evidence')
        if status not in ('searched', 'unknown', 'open', 'awaiting'):
            raise ValueError(f"Missing evidence type for {g['id']}")
        if status in ('searched','open') and not all(g.get(k) for k in ('date','scope')):
            raise ValueError(f"Missing dated source or search scope in {g['id']}")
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

def expected_contract(record, contracts, groups=None):
    contract = contracts.get(record['contract'])
    if (not contract or contract['kind'] != record['kind']
            or sorted(contract['setups']) != sorted(record['setups'])
            or sorted(contract['tasks']) != sorted(record['tasks'])
            or contract.get('endpoints') != record.get('endpoints')
            or not NAME.fullmatch(contract['proposition'])):
        raise ValueError(f"Setup does not match the Lean contract for {record['id']}")
    if contract.get('parameters') == 'tracking':
        setup = groups['setups'][record['setups'][0]]['tracking']
        task = groups['tasks'][record['tasks'][0]]['lean']
        if (not NAME.fullmatch(task) or setup['positions'] not in ('indexed', 'token')
                or not re.fullmatch(r'mask\.[a-z]+(?:-[a-z]+)*', setup['mask'])):
            raise ValueError(f"Invalid tracking setup in {record['id']}")
        decoded = f'(NNExpressivity.Tracking.Mask.ofAtlasId "{setup["mask"]}").get (by decide)'
        return f"{contract['proposition']} {task} .{setup['positions']} ({decoded})"
    return contract['proposition']


RECEIPT = ROOT / '.lake/verification/atlas-claims.json'


def verification_digest():
    digest = hashlib.sha256()
    files = [*ROOT.glob('lean/**/*.lean'), *ROOT.glob('catalog/**/*.json'),
             ROOT/'lean-toolchain', ROOT/'lakefile.toml', ROOT/'lake-manifest.json',
             ROOT/'scripts/check_lean.py', ROOT/'scripts/audit_theorems.lean', ROOT/'scripts/registry.py',
             ROOT/'scripts/families.py']
    for path in sorted(files):
        digest.update(str(path.relative_to(ROOT)).encode())
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def verification_receipt(revision, required=False):
    receipt = json.loads(RECEIPT.read_text()) if RECEIPT.exists() else {}
    if (type(receipt.get('theoremCount')) is int
            and receipt.get('digest') == verification_digest()
            and (not revision or receipt.get('revision') == revision)):
        return receipt
    if required:
        raise ValueError('Missing or stale Lean verification. Run python3 scripts/check_lean.py.')
    return {}
