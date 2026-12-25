"""One graph supplies the two family views and their Lean cross-checks."""
from collections import deque
import json
from pathlib import Path

CATALOG = Path(__file__).resolve().parents[1] / 'catalog' / 'families.json'
MARKS = {(True, True): '=', (True, False): '⊊', (False, True): '⊋',
         (False, False): '∥', (None, False): '⊉', (False, None): '⊈',
         (True, None): '⊆', (None, True): '⊇', (None, None): '?'}


def closure(nodes, facts):
    """Propagate X ⊆ Y transitively. Refute X ⊆ Y only via A ⊆ X, A ⊈ B, Y ⊆ B."""
    outgoing = {n: [] for n in nodes}
    exclusions = []
    for a, mark, b, source in facts:
        if a not in nodes or b not in nodes or mark not in ('⊆', '⊈'):
            raise ValueError(f'Bad inclusion edge {a} {mark} {b}')
        proof = {'from': a, 'to': b, 'yes': mark == '⊆', 'source': source}
        (outgoing[a] if proof['yes'] else exclusions).append(proof)
    yes = {}
    for start in nodes:
        yes[start, start] = []
        todo = deque([start])
        while todo:
            u = todo.popleft()
            for step in outgoing[u]:
                v = step['to']
                if (start, v) not in yes:
                    yes[start, v] = yes[start, u] + [step]
                    todo.append(v)

    def proof(x, y):
        paths = (yes[e['from'], x] + [e] + yes[y, e['to']] for e in exclusions
                 if (e['from'], x) in yes and (y, e['to']) in yes)
        no = min(paths, key=len, default=None)
        if (x, y) in yes:
            if no is not None:
                raise ValueError(f'Conflicting inclusion evidence for {x} ⊆ {y}')
            return dict(value=True, steps=yes[x, y])
        return dict(value=False if no else None, steps=no or [])

    return {(x, y): proof(x, y) for x in nodes for y in nodes}


def build(db, verified):
    spec = json.loads(CATALOG.read_text(encoding='utf-8'))
    models, classes = spec['models'], spec['classes']
    nodes = {**models, **classes}
    sources = {}
    for key, entry in models.items():
        entry.update(setup=key, title=db['setups'][key]['title'])
    for a, _, b, key in spec['facts']:
        if key in spec['references']:
            ref = spec['references'][key]
            sources[key] = dict(**ref, label='Mathematical argument · outside Lean')
            continue
        result = db['results'][key]
        for node in (a, b):
            if node in models and node not in result['setups']:
                raise ValueError(f'{key} does not cover {node}')
        sources[key] = dict(title=result['title'], url=f'result-{key}.html',
                            note=result['correspondence'],
                            label='Lean checked' if key in verified else 'Lean check pending')
    directions = closure(nodes, spec['facts'])
    cells = {}
    for x in models:
        cells[x] = {}
        for y in nodes:
            fwd, rev = directions[x, y], directions[y, x]
            cells[x][y] = dict(forward=fwd, reverse=rev, mark=MARKS[fwd['value'], rev['value']])
    return dict(models=list(models), classes=list(classes), nodes=nodes,
                sources=sources, cells=cells)


def lean_probes(db):
    """Audit the generated Boolean matrix against the independently proved decision table."""
    data = build(db, {})
    yield 'open NNExpressivity.Families in'
    yield 'example : True := by'
    for x in data['models']:
        for y in data['models']:
            value = data['cells'][x][y]['forward']['value']
            if value is None:
                raise ValueError(f'Missing model comparison for {x} and {y}')
            a, b = data['nodes'][x]['lean'], data['nodes'][y]['lean']
            yield (f'  have : Profile.included (Setup.{a}).profile (Setup.{b}).profile = '
                   f'{str(value).lower()} := by decide')
    yield '  trivial'
