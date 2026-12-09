"""Check the library, public catalog declarations, and downstream client."""
import re
import subprocess
import os
import tempfile
from pathlib import Path
from registry import ROOT, load

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def main():
    registry = load()
    results = list(registry['results'].values())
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
        file.write_text('\n'.join(['import '+m for m in modules] + [checks] +
                                  ['#print axioms '+n for n in names])+'\n')
        out = subprocess.check_output(['lake','env','lean',str(file)],cwd=ROOT,text=True)
        print(next(line for line in out.splitlines() if line.startswith('Audited ')))
        for name in names:
            report = re.search(r"'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out)
            if not report:
                raise ValueError(f'Missing axiom report for {name}')
            used = {ax.strip() for ax in report[1].split(',')} if report[1] else set()
            if used - ALLOWED:
                raise ValueError(f'Unexpected axioms for {name}: {used - ALLOWED}')
    subprocess.run(['lake','-d','examples/downstream','build'], cwd=ROOT, check=True,
                   env={**os.environ, 'MATHLIB_NO_CACHE_ON_UPDATE':'1'})
    print(f'Checked {len(names)} registered declarations and the downstream client.')


if __name__ == '__main__':
    main()
