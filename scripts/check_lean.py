"""Check the library, public catalog declarations, and downstream client."""
import json
import re
import subprocess
import os
import tempfile
from pathlib import Path
from families import lean_probes
from registry import ROOT, RECEIPT, expected_contract, load, verification_digest

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def main():
    registry = load()
    results = [r for r in registry['results'].values() if r.get('declaration')]
    contracts = json.loads((ROOT/'catalog/contracts.json').read_text())
    digest = verification_digest()
    evidence = {}
    subprocess.run(['lake','build'], cwd=ROOT, check=True)
    modules = []
    for path in sorted((ROOT/'lean').rglob('*.lean')):
        parts = path.relative_to(ROOT/'lean').with_suffix('').parts
        modules.append('.'.join(x if re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', x)
                                else '«'+x+'»' for x in parts))
    names = [r['declaration'] for r in results] + [r['lean'] for r in registry['tasks'].values() if r.get('lean')]
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / 'Audit.lean'
        checks = (ROOT/'scripts/audit_theorems.lean').read_text()
        probes = list(lean_probes(registry))
        for r in results:
            name = r['declaration']
            if r.get('contract'):
                prop = expected_contract(r, contracts, registry)
                probes.append(f"example : {prop} := @{name}")
            probes += [f'#eval IO.println "BEGIN {name}"', f'#check @{name}',
                       f'#eval IO.println "END {name}"']
        file.write_text('\n'.join(['import '+m for m in modules] + [checks] + probes +
                                  ['#print axioms '+n for n in names])+'\n')
        out = subprocess.check_output(['lake','env','lean',str(file)],cwd=ROOT,text=True)
        summary = re.search(r'^Audited (\d+) project theorems\.$', out, re.M)
        if not summary:
            raise ValueError('Missing Lean theorem audit total')
        theorem_count = int(summary[1])
        print(summary[0])
        for name in names:
            report = re.search(r"'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out)
            if not report:
                raise ValueError(f'Missing axiom report for {name}')
            used = {ax.strip() for ax in report[1].split(',')} if report[1] else set()
            if used - ALLOWED:
                raise ValueError(f'Unexpected axioms for {name}: {used - ALLOWED}')
        for r in results:
            name = r['declaration']
            signature = out.split(f'BEGIN {name}\n',1)[1].split(f'\nEND {name}',1)[0]
            evidence[r['id']] = dict(declaration=name, signature=signature,
                                     contract=r.get('contract'))
    subprocess.run(['lake','-d','examples/downstream','build'], cwd=ROOT, check=True,
                   env={**os.environ, 'MATHLIB_NO_CACHE_ON_UPDATE':'1'})
    if verification_digest() != digest:
        raise RuntimeError('Verification inputs changed during the build')
    revision = os.getenv('GITHUB_SHA') or subprocess.check_output(
        ['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    RECEIPT.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w',dir=RECEIPT.parent,delete=False) as tmp:
        json.dump(dict(digest=digest, revision=revision, theoremCount=theorem_count, results=evidence), tmp)
    Path(tmp.name).replace(RECEIPT)
    print(f'Checked {len(names)} registered declarations and the downstream client.')


if __name__ == '__main__':
    main()
