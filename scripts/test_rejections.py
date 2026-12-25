"""Exercise rejection paths without touching any live source or result."""
import json
import sys
import shutil
from unittest.mock import patch
import tempfile
import unittest
from pathlib import Path
from registry import ROOT, location, expected_contract, verification_receipt, load
from build_site import build, lean_code_lines
from families import closure, build as build_families

sys.path.insert(0, str(ROOT / 'docs/expressivity'))
from build_papers import audit_record
from build_catalog import bundle


class RejectionTests(unittest.TestCase):
    def test_inclusion_directions(self):
        facts = [('a', '⊆', 'x', 'p'), ('a', '⊈', 'b', 'q'), ('y', '⊆', 'b', 'r')]
        graph = closure('abxy', facts)
        self.assertIs(graph['x', 'y']['value'], False)
        self.assertIsNone(graph['y', 'x']['value'])
        self.assertIsNone(graph['b', 'a']['value'])
        with self.assertRaisesRegex(ValueError, 'Conflicting inclusion'):
            closure('abxy', facts + [('x', '⊆', 'y', 's')])

    def test_language_matrix(self):
        data = build_families(load(), {})
        cells = data['cells']
        self.assertIsNone(cells['nd-path']['fb-ta']['forward']['value'])
        self.assertIs(cells['nd-path']['fb-ta']['reverse']['value'], False)
        self.assertEqual(cells['hard-stack']['dcfl']['mark'], '⊊')
        self.assertEqual(cells['nd-path']['cfl']['mark'], '=')
        self.assertEqual(cells['mamba2-bit']['gated-rounded']['mark'], '∥')
        for proof in data['sources'].values():
            self.assertNotEqual(proof['label'], 'Lean checked')

    def test_family_contract_mismatch(self):
        import families
        spec = json.loads(families.CATALOG.read_text(encoding='utf-8'))
        db = load()
        with patch.object(families, 'CATALOG') as catalog:
            edge = next(e for e in spec['facts'] if e[0] == 'mamba-bit' and e[2] == 'reg')
            edge[1] = '⊈'
            catalog.read_text.return_value = json.dumps(spec)
            with self.assertRaisesRegex(ValueError, 'Unsupported direction'):
                build_families(db, {})
            edge[1] = '⊆'
            spec['models']['fo-relu']['lean'] = 'lstm'
            catalog.read_text.return_value = json.dumps(spec)
            with self.assertRaisesRegex(ValueError, 'Lean constructor'):
                build_families(db, {})

    def test_lean_source_line_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp)/'Counter.lean'
            source.write_text(
                '/- outer comment\n/- nested -/\n-/ def msg := "-- /- text"\n'
                '\n-- comment only\nexample : True := by /- inline -/ trivial\n')
            self.assertEqual(lean_code_lines(source), 2)

    def test_missing_lean_declaration(self):
        record = json.loads((ROOT/'catalog/results/prefix-xor.json').read_text())
        record['declaration'] += '_missing'
        with self.assertRaisesRegex(ValueError, 'Expected one theorem'):
            location(record)

    def test_registered_endpoints_and_semantics(self):
        contracts=json.loads((ROOT/'catalog/contracts.json').read_text())
        records=load()['results']
        for key,wrong in [('dyadic-clock-obstruction','rational-clock'),
                          ('rational-clock-obstruction','dyadic-clock')]:
            with self.assertRaisesRegex(ValueError,'Setup does not match'):
                expected_contract(dict(records[key],setups=[wrong]),contracts)
        sim=records['uniform-simulation']
        endpoints=sim['endpoints']
        with self.assertRaisesRegex(ValueError,'Setup does not match'):
            expected_contract(dict(sim,endpoints=dict(source=endpoints['target'],
                                                        target=endpoints['source'])),contracts)

    def test_published_claim_keeps_url_and_credit_when_formalized(self):
        receipt=verification_receipt('',required=True)
        checked=receipt['results'].copy()
        key='fixture-parity'
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)
            catalog=path/'catalog'
            shutil.copytree(ROOT/'catalog',catalog)
            record=catalog/'results'/f'{key}.json'
            full=json.loads((catalog/'results/finite-word-parity.json').read_text())
            paper='fixture'
            (catalog/'papers/fixture.json').write_text(json.dumps(dict(
                id=paper,title='Fixture paper',version='v1',viewer=False,
                recordUrl='https://example.org/fixture/v1',pdf='https://example.org/fixture/v1.pdf',
                archiveStem='fixture')))
            full.update(id=key,origin='literature',paper=paper,locator='Theorem 1',
                        authors=['Fixture paper authors'])
            # This fixture attaches exactly the proposition/declaration already checked by Lean.
            checked[key]=checked['finite-word-parity']
            draft=dict(full)
            for field in ('module','declaration','contract','formalizers'):
                del draft[field]
            for stage,row,status in [('before',draft,'Literature result · Awaiting Lean'),
                                     ('after',full,'Literature result · Lean checked')]:
                record.write_text(json.dumps(row))
                output=path/stage
                output.mkdir()
                verified=checked.copy()
                if stage=='before': del verified[key]
                with patch('build_site.load',return_value=load(catalog)), patch('build_site.verification_receipt',return_value=dict(receipt,results=verified)):
                    build(output,'')
                url=f'result-{key}.html'
                page=(output/url).read_text()
                homepage=(output/'index.html').read_text()
                self.assertIn(f'<strong>{len(verified):,}</strong><span>Lean-checked catalog results',homepage)
                self.assertIn(f"<strong>{receipt['theoremCount']:,}</strong><span>Lean theorem declarations",homepage)
                self.assertIn(status,page)
                self.assertIn('Fixture paper authors',page)
                self.assertIn('No independent review recorded',page)
                self.assertIn(url,(output/'source-fixture.html').read_text())
                variants=json.loads((output/'architectures.json').read_text())['variants']
                self.assertIn(url,(output/'task-final-parity.html').read_text())
                for setup in row['setups']:
                    self.assertIn(key,[r['id'] for r in variants[setup]['claims']])
                entries=json.loads((output/'search.json').read_text())
                self.assertEqual(next(r['label'] for r in entries if r['url']==url),status)

                self.assertEqual('Checked signature' in page,stage=='after')

    def test_tracking_without_current_verification(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            receipt = folder/'receipt.json'
            with patch('registry.RECEIPT', receipt):
                for state in ('missing', 'stale'):
                    if state == 'stale':
                        receipt.write_text(json.dumps({'digest':'old', 'results':{}}))
                    output = folder/state
                    output.mkdir()
                    build(output,'')
                    homepage = (output/'index.html').read_text()
                    self.assertIn('<strong>Pending</strong><span>Lean theorem declarations',homepage)
                    self.assertIn('<strong>Pending</strong><span>Lean-checked catalog results',homepage)
                    config = (output/'configure.html').read_text()
                    self.assertIn('Declaration verification pending',config)
                    self.assertNotIn('Atlas result · Lean checked',config)
                    for key in ('indexed-a4z5-prefix','positionless-a4z5-prefix'):
                        claim = (output/f'result-{key}.html').read_text()
                        self.assertIn('Declaration verification pending',claim)
                        self.assertNotIn('Setup checked',claim)
                    with self.assertRaisesRegex(ValueError,'Missing or stale'):
                        verification_receipt('',required=True)

    def test_moved_published_statement(self):
        folder = next((ROOT/'lean/Papers').glob('01-*'))
        record = json.loads((folder/'paper-index.json').read_text())
        paper = json.loads((ROOT/'catalog/papers/01.json').read_text())
        source = ROOT/'.cache/sources'/paper['archiveStem']/paper['mainTex']
        with tempfile.TemporaryDirectory() as tmp:
            test = Path(tmp)
            (test/'RESULTS.md').write_bytes((folder/'RESULTS.md').read_bytes())
            record['results'][0]['at'] = [0, 1]
            index = test/'paper-index.json'
            index.write_text(json.dumps(record))
            with self.assertRaises(KeyError) as caught:
                audit_record(index, source, bundle()['claims'])
            self.assertEqual(caught.exception.args, ((0, 1),))


if __name__ == '__main__':
    unittest.main()
