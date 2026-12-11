"""Lean must reject the registered proof when either tracking control changes."""
import copy
import json
import subprocess
import tempfile
from pathlib import Path

from registry import ROOT, expected_contract, load


def main():
    catalog = load()
    contracts = json.loads((ROOT / 'catalog/contracts.json').read_text())
    checks = ['import NNExpressivity']
    checks += [
        'open NNExpressivity.Tracking',
        'def keys (id : String) (i : Nat) := (Mask.ofAtlasId id).map fun m => m.visible [0,1,2] i',
        'example : keys "mask.full" 1 = some [0,1,2] := by decide',
        'example : keys "mask.causal" 0 = some [0] := by decide',
        'example : keys "mask.causal-excluding-self" 0 = some [] := by decide',
        'example : (Mask.ofAtlasId "causal").isNone := by decide',
        'example : (Mask.ofAtlasId "mask.prefix-inclusive").isNone := by decide',
        'example : (Mask.ofAtlasId "mask.prefix-strict").isNone := by decide',
        'example : keys "mask.future" 1 = some [1,2] := by decide',
        'example : keys "mask.future-excluding-self" 2 = some [] := by decide',
        'example : keys "mask.self" 1 = some [1] := by decide',
        'example : ((Mask.ofAtlasId "mask.causal-except" (some fun _ j => j == 1)).map '
        'fun m => m.visible [0,1,2] 2) = some [0,2] := by decide',
        'example : (Mask.ofAtlasId "mask.causal-except").isNone := by decide',
        'example : (Mask.ofAtlasId "query.any").isNone := by decide',
        'example : (Mask.ofAtlasId "mask-profile.causal-or-full").isNone := by decide',
    ]
    # Supply an exclusion predicate so a stale exclusion ID cannot pass merely
    # because the optional argument was omitted.
    for retired in ('mask.causal-exclusive', 'mask.suffix-inclusive', 'mask.suffix-strict', 'mask.prefix-except'):
        checks.append(f'example : (Mask.ofAtlasId "{retired}" (some fun _ _ => false)).isNone := by decide')
    for record in catalog['results'].values():
        if contracts.get(record.get('contract'), {}).get('parameters') != 'tracking':
            continue
        proof = record['declaration']
        checks.append(f"example : {expected_contract(record, contracts, catalog)} := @{proof}")
        for field, options in [('positions', ('indexed', 'token')), ('mask', ('mask.full', 'mask.causal'))]:
            changed = copy.deepcopy(catalog)
            setup = changed['setups'][record['setups'][0]]['tracking']
            setup[field] = next(option for option in options if option != setup[field])
            altered_contract = expected_contract(record, contracts, changed)
            checks.append(f"#check_failure (show {altered_contract} from @{proof})")
    with tempfile.TemporaryDirectory() as tmp:
        fixture = Path(tmp) / 'TrackingDrift.lean'
        fixture.write_text('\n'.join(checks)+'\n')
        subprocess.run(['lake', 'env', 'lean', str(fixture)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
