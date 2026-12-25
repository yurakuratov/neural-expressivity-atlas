"""One graph supplies the two family views and their Lean cross-checks."""
from collections import deque
import json
from pathlib import Path

CATALOG = Path(__file__).resolve().parents[1] / 'catalog' / 'families.json'
MARKS = {(True, True): '=', (True, False): '⊊', (False, True): '⊋',
         (False, False): '∥', (None, False): '⊉', (False, None): '⊈',
         (True, None): '⊆', (None, True): '⊇', (None, None): '?'}


# Stable IDs bind the displayed models to the constructors used by the Lean probes.
SETUPS = {
    'fo-relu': 'reluRNN', 'fo-sigmoid': 'sigmoidRNN', 'fo-tanh': 'tanhRNN',
    'fo-gru': 'gru', 'fo-lstm': 'lstm', 'hard-stack': 'hardStack',
    'frames': 'frames', 'nd-path': 'ndPath', 'mamba-bit': 'mambaBit',
    'mamba2-bit': 'mambaTwoBit', 'gated-rounded': 'gatedRounded',
}


def contract_edges():
    """Only these directed statements follow directly from the registered contracts."""
    def strict(a, b):
        return {(a, '⊆', b), (b, '⊈', a)}

    def equal(a, b):
        return {(a, '⊆', b), (b, '⊆', a)}

    return {
        'lf_recurrent_classes': set().union(*(equal(m, 'reg') for m in SETUPS if m.startswith('fo-'))),
        'lf_path_eq_context_free': equal('nd-path', 'cfl'),
        'lf_regular_lt_stack': strict('reg', 'hard-stack'),
        'lf_stack_lt_path': strict('hard-stack', 'nd-path'),
        'lf_scan_lt_regular': strict('mamba-bit', 'reg'),
        'lf_gated_lt_regular': strict('gated-rounded', 'reg'),
        'lf_scan_gated_incomparable': {('mamba-bit', '⊈', 'gated-rounded'),
                                       ('gated-rounded', '⊈', 'mamba-bit')},
        'lf_hard_to_frames': {('hard-stack', '⊆', 'frames')},
        'lf_frames_to_hard': {('frames', '⊆', 'hard-stack')},
        'lf_mamba_to_two': {('mamba-bit', '⊆', 'mamba2-bit')},
        'lf_two_to_mamba': {('mamba2-bit', '⊆', 'mamba-bit')},
    }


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
    if {key: entry.get('lean') for key, entry in models.items()} != SETUPS:
        raise ValueError('Setup ID does not match the Lean constructor')
    allowed = contract_edges()
    for key, entry in models.items():
        entry.update(setup=key, title=db['setups'][key]['title'])
    for a, mark, b, key in spec['facts']:
        if key in spec['references']:
            ref = spec['references'][key]
            sources[key] = dict(**ref, label='Mathematical argument · outside Lean')
            continue
        result = db['results'][key]
        if (a, mark, b) not in allowed.get(result.get('contract'), set()):
            raise ValueError(f'Unsupported direction for {key}: {a} {mark} {b}')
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
