"""Prepare only the audited TeX members. Always verify their uncompressed bytes."""
import hashlib
import io
import json
import subprocess
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / '.cache' / 'sources'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prepare():
    for path in sorted((ROOT / 'catalog/papers').glob('*.json')):
        paper = json.loads(path.read_text())
        files = paper.get('auditSources', {})
        if not files:
            continue
        dest = CACHE / paper['archiveStem']
        if all((dest / f).is_file() and digest((dest / f).read_bytes()) == h for f, h in files.items()):
            continue
        payload = subprocess.check_output(['curl', '-fLsS', '--retry', '3', '--max-time', '120', paper['sourceUrl']])
        with tarfile.open(fileobj=io.BytesIO(payload)) as archive:
            for name, expected in files.items():
                if Path(name).name != name or not archive.getmember(name).isfile():
                    raise ValueError(f'Invalid TeX member {name}')
                data = archive.extractfile(name).read()
                if digest(data) != expected:
                    raise ValueError(f'Checksum mismatch for {name} in {path.name}')
                dest.mkdir(parents=True, exist_ok=True)
                (dest / name).write_bytes(data)


if __name__ == '__main__':
    prepare()
