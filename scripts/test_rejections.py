"""Exercise rejection paths without touching any live source or result."""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from registry import ROOT, location

sys.path.insert(0, str(ROOT / 'docs/expressivity'))
from build_papers import audit_record
from build_catalog import bundle


class RejectionTests(unittest.TestCase):
    def test_missing_lean_declaration(self):
        record = json.loads((ROOT/'catalog/results/prefix-xor.json').read_text())
        record['declaration'] += '_missing'
        with self.assertRaisesRegex(ValueError, 'Expected one theorem'):
            location(record)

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
