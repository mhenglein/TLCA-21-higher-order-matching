"""Small ordinary normal forms for research/neutral.md. Python 3, no packages.

Applications are tuples (head, children...). V contains ('k', body)
for k (lambda z. body) with the level of z given by k-nesting. W
contains ('q', child). The marker signature is disjoint from V.
"""
from functools import lru_cache
from itertools import product

A, B, C, D = ('a',), ('b',), ('#fresh',), ('dummy',)
I = ('hole',)
RIGID = ('#new', I)


def nodes(t):
    yield t[0]
    for child in t[1:]:
        yield from nodes(child)


def size(t):
    return sum(1 for _ in nodes(t))


def rank(t):
    return size(t), -len({x for x in nodes(t) if x.startswith('#')})


def replace(t, name, value):
    if t[0] == name:
        return value
    return (t[0], *(replace(u, name, value) for u in t[1:]))


def apply(w, context, name='hole'):
    if w[0] == 'q':
        return replace(context, name, apply(w[1], context, name))
    return (w[0], *(apply(u, context, name) for u in w[1:]))


def binder(depth):
    return f'z{depth}'


@lru_cache(None)
def inputs(size, depth=0):
    if size == 1:
        return [A, B] + [(binder(j),) for j in range(depth)]
    return ([('k', t) for t in inputs(size-1, depth+1)] +
            [('F', t) for t in inputs(size-1, depth)] +
            [('P', s, t) for i in range(1, size-1)
             for s in inputs(i, depth) for t in inputs(size-i-1, depth)])


@lru_cache(None)
def bodies(size, unary=('q', 'F', '#old')):
    if size == 1:
        return [A, B, ('#leaf',)]
    return ([(h, t) for h in unary for t in bodies(size-1, unary)] +
            [('P', s, t) for i in range(1, size-1)
             for s in bodies(i, unary) for t in bodies(size-i-1, unary)])


def returns(v):
    depth = 0
    while v[0] == 'k':
        v = v[1]
        depth += 1
    return v[0] in {binder(j) for j in range(depth)}


def eval_v(v, w, depth=0):
    if v[0] == 'k':
        return apply(w, eval_v(v[1], w, depth+1), binder(depth))
    return (v[0], *(eval_v(u, w, depth) for u in v[1:]))


def tests(v, w, hits, depth=0):
    """Each output is a fixed assigned context and its required image."""
    if v[0] != 'k':
        return [r for child in v[1:] for r in tests(child, w, hits, depth)]
    if 'q' not in nodes(w):
        hits.add('omit')
        return [(C, w)]
    z = binder(depth)
    r = eval_v(v[1], w, depth+1)
    if r == (z,):
        hits.add('identity')
        aux = [] if v[1] == (z,) else [(B, B)]
        if aux:
            hits.add('indirect identity')
        return [(I, apply(w, I))] + aux
    if z in nodes(r):
        hits.add('uses')
        return [(RIGID, apply(w, RIGID))]
    tail = tests(v[1], w, hits, depth+1)
    if w[0] == 'q':
        hits.add('discard')
        return [(B, B)] + tail
    hits.add('split')
    return [(C, apply(w, C))] + tail


def check_rows():
    # Here b is the auxiliary leaf, so V and the unassigned W cannot use b.
    vs = [v for i in range(1, 6) for v in inputs(i) if 'b' not in nodes(v)]
    ws = [w for i in range(1, 5) for w in bodies(i) if 'b' not in nodes(w)]
    aux = [w for i in range(1, 5) for w in bodies(i)]
    obs = {}
    for w in ws:
        for f in [I, B, C, RIGID]:
            obs.setdefault((f, apply(w, f)), set()).add(w)
    hits = set()
    pairs = 0
    for v in vs:
        out = {w: eval_v(v, w) for w in ws}
        for w in ws:
            req = tests(v, w, hits)
            candidates = set(ws)
            for test in req:
                candidates.intersection_update(obs[test])
            assert w in candidates, (v, w, req)
            assert all(out[z] == out[w] for z in candidates), (v, w, req)
            pairs += len(candidates)
            main = [(f, t) for f, t in req if f != B]
            assert len(main) <= size(v)
            same = [(f, t) for f, t in main if rank(t) >= rank(out[w])]
            if same:
                assert main == same and len(main) == 1 and main[0][1] == out[w]
                f = main[0][0]
                assert f == C or (f == I and returns(v))
                assert len(req) == 1 or f == I
        for w in aux:
            original = eval_v(v, w) == B
            test = v[0] == 'k' and apply(w, I if returns(v) else D) == B
            assert original == test, (v, w)
    assert hits == {'omit', 'identity', 'indirect identity', 'uses', 'discard', 'split'}
    print(f'{len(vs)*len(ws)} main rows, {pairs} replacements, {len(vs)*len(aux)} auxiliaries')


def fold(t, assign):
    """Evaluate identities, constants and the renamed variable."""
    if t[0] in assign:
        v = assign[t[0]]
        return fold(t[1], assign) if v == I else v
    return (t[0], *(fold(x, assign) for x in t[1:]))


def check_deletion():
    variables = ('q1', 'spawn', 'later', 'q2')
    ws = [w for i in range(1, 6) for w in bodies(i, variables + ('F',))]
    cases = 0
    for w in ws:
        # q1 and q2 are two occurrences of the same parameter on this row.
        for first, later in product(('I', 'K-return', 'K-stop'), repeat=2):
            ky = first != 'I'
            main = {'q1': ('#1',) if ky else I, 'spawn': I,
                    'later': I if later == 'I' else ('#l',), 'q2': ('#2',) if ky else I}
            t = fold(w, main)
            if any(x in nodes(t) for x in ('#1', '#l', '#2')):
                continue
            assert fold(w, dict(main, q2=main['q1'])) == t
            aux = dict(main, spawn=B, later=D if later == 'K-stop' else I,
                       q2=D if first == 'K-stop' else I)
            if fold(w, aux) == B:
                assert fold(w, dict(aux, q2=aux['q1'])) == B
                cases += 1
            if not ky:
                own = dict(aux, q1=B, spawn=I)
                if fold(w, own) == B:
                    assert fold(w, dict(own, q2=B)) == B
                    cases += 1
    print(f'{cases} live auxiliary deletion checks')


if __name__ == '__main__':
    check_rows()
    check_deletion()
