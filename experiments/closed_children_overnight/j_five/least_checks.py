"""Exact column and cut controls for §23.2. Python 3.9+, no dependencies."""
from collections import Counter
from itertools import combinations, product

from bounded_returns import (G, I, K, P, S, arrow, b, domains, fst, g, lam,
                             normal, o, order, require, run, snd)
from budget_reference import checks, raw
from least_budget import LOCAL, children, contract, project, solve
from least_tables import D, H, slot
from lists_prepare import check


def compare():
    totals = Counter()
    for types, rs, cap in checks():
        reference, _ = raw(types, rs, cap)
        n, t, info = solve(types, rs, cap)
        other = run(types, rs, cap)
        assert other.status != 'UNKNOWN' and reference != 'UNKNOWN'
        assert reference == n == other.minimum
        totals['trials'] += 1
        totals['terms'] += int(t is not None)
        totals['states'] += info['states']
    assert (totals['trials'], totals['terms']) == (59, 40)
    print('scalar comparisons', dict(totals))


def columns():
    """Local transition identity on small abstract matrices.

    Use the same index for the two rows. Allow p in different positions
    and collisions after erasure. These need not be reachable matrices.
    """
    ty = arrow(P, P, S, S, o)
    vectors = [xs for xs in grid_for_slots(ty) if xs.count(H) <= 1]
    rows = [(0, LOCAL if H in xs else 0, xs) for xs in vectors]
    # A quiet block, a fresh pin, an empty block, and a mixed menu.
    new = arrow(S, o, o)
    head = arrow(new, o, o)
    counts = Counter()
    for a, c in combinations(rows, 2):
        full = (domains(ty), tuple(sorted((a, c))))
        short, keep = contract(full)
        if len(keep) == 4:
            continue
        counts['matrices'] += 1
        assert len(short[1]) == 2
        for j in range(4):
            choices = [l for l in keep if full[0][j] == full[0][l] and
                       all(r[2][j] == r[2][l] for r in full[1])]
            assert len(choices) == 1
            assert all(H != r[2][j] or j in keep for r in full[1])
        for blocks in (((0, (2, D)),), ((0, (H, D)),), ((1, ()),),
                       ((0, (2, H)), (0, (2, D)))):
            left = children(full, head, {r: blocks for r in full[1]})
            right = children(short, head, {r: blocks for r in short[1]})
            for v, u in zip(left, right):
                fixed = keep + tuple(range(4, len(v[0])))
                assert tuple(sorted(project(r, fixed) for r in v[1])) == u[1]
                assert contract(u)[0] == contract(v)[0]
                counts['children'] += 1
            if blocks == ((0, (H, D)),) and len(left[0][1]) == 1:
                counts['coincident'] += 1
    assert counts['coincident'] > 0

    # Distinct physical binders, equal quiet readings after a second call.
    st = ((S,), ((0, 0, (2,)), (1, 0, (2,))))
    v, = children(st, arrow(G, o), {r: ((0, (2,)),) for r in st[1]})
    assert contract(v) == (st, (0,))
    # On a pin at the second call they must instead stay separate.
    u, = children(st, arrow(G, o), {r: ((0, (H,)),) for r in st[1]})
    assert contract(u)[1] == (0, 1)
    assert len(contract(u)[0][1]) == 2
    # Types and actual projection indices matter even on quiet rows.
    assert contract(((S, P, P), ((0, 0, (2, 2, 3)),)))[1] == (0, 1, 2)
    print('column checks', dict(counts))


def grid_for_slots(ty):
    return product(*(range(len(domains(c))+2) for c in domains(ty)))


def boundaries(pure):
    hit = g(I)
    assert solve([], [], 0, pure)[0] == (None if pure else 0)
    assert solve([], [(0, ())], 0, pure)[0] is None
    assert solve([S], [(0, (K(hit),))], 0, pure)[0] == (None if pure else 0)
    for types, ts in [([S, o], (K(hit), b)), ([G], (lam([S], lambda _: hit),))]:
        k, t, info = solve(types, [(0, ts)], 0, pure)
        assert k == 0 and info['rank'] == 2 and info['empty'] == 1
        if pure and types == [G]:
            assert normal(t) == normal(lam([G], lambda h: h(I)))
    # Every viable move gives just this same state, with no base case.
    # Distinct dark last coordinates avoid a prior source conflict.
    loop = [(0, (I, hit, b, I)), (0, (I, b, hit, K(b)))]
    for cap in (0, 3):
        n, _, info = solve([S, o, o, S], loop, cap, pure)
        assert n is None and info['roots'] == info['states'] == 1 and not info['facts']
    twice = lam([S], lambda h: g(lam([o], lambda v: h(h(v)))))
    rs = [(0, ((g, twice)[i % 2],)) for i in range(37)]
    n, _, info = solve([G], rs, 1, pure)
    assert n == info['labels'] == 1
    # Distinct input tuples, identical shifted data at their local rows.
    rs = [(0, (h, z)) for h, z in product((g, twice), (b, hit))]
    n, _, info = solve([G, o], rs, 2, pure)
    assert n == info['labels'] == 2 and info['nodes'] == [(0,), (2,)]


def unequal(pure):
    # Separate three different observers with two binary selectors.
    dead = lam([S], lambda _: b)
    rs = [(0, (fst if i == 0 else snd, snd if i == 2 else fst) +
           tuple(g if j == i else dead for j in range(3))) for i in range(3)]
    types = [P, P, G, G, G]
    assert solve(types, rs, 2, pure)[0] is None
    n, _, info = solve(types, rs, 3, pure)
    assert n == 3 and info['rank'] == 4
    assert [x for x, in info['nodes']] == [0, 0, 1, 0, 0, 1, 0, 1]
    require(types, rs, 3, pure=pure)
    require(types, rs, 1, pure=pure, node_only=True)


def identical(m):
    def compose(hs, v):
        for h in reversed(hs):
            v = h(v)
        return v
    y = lam([S]*m, lambda *hs: g(lam([o], lambda v: compose(hs, v))))
    assert order(arrow(y.ty, o)) == 4
    for j in range(m):
        check(y(*(I if i != j else K(b) for i in range(m))), 0, False)
    for pure in (True, False):
        rs = [(0, (y,))]
        n, _, info = solve([y.ty], rs, m, pure)
        assert n == m and info['states'] == 2 and info['nodes'] == [(0,)]+[(1,)]*m
        assert solve([y.ty], rs, m-1, pure)[0] is None
        require([y.ty], rs, m, pure=pure)


def mixed(m):
    base = arrow(*([o]*m), o)
    cb = arrow(base, base)
    assert order(arrow(arrow(cb, o), o)) == 5

    def supply(i):
        def apply(h, v):
            f = lam([o]*m, lambda *xs: v if i == m else xs[i])
            return h(f, *(v if j == i else b for j in range(m)))
        return lam([cb], lambda h: g(lam([o], lambda v: apply(h, v))))

    def sample(drop):
        return lam(domains(cb), lambda f, *xs: f(*(x if j != drop else b
                                                     for j, x in enumerate(xs))))

    ys = [supply(i) for i in range(m+1)]
    # A selector test distinguishes each ordinary index from all others.
    for i, y in enumerate(ys):
        check(y(sample(None)), 0, True)
        check(y(lam(domains(cb), lambda *_: g(I))), 0, False)
        for j in range(m):
            check(y(lam(domains(cb), lambda f, *xs: xs[j])), 0, i == j)
            check(y(sample(j)), 0, i != j)
    # Check every allowed quiet or one-pin probe on the proposed callback
    # and on the m replacements used to force the projection pins.
    for xs in grid_for_slots(cb):
        if xs.count(H) > 1:
            continue
        w = int(H in xs)
        args = tuple(slot(len(domains(c)), x, w) for x, c in zip(xs, domains(cb)))
        for drop in [None]+list(range(m)):
            yes = xs[0] == H or any(xs[0] == 2+i and xs[i+1] == H and drop != i
                                    for i in range(m))
            check(sample(drop)(*args), w, yes)
    if m <= 2:
        for pure in (True, False):
            rs = [(0, (y,)) for y in ys]
            t = [ys[0].ty]
            assert solve(t, rs, m, pure)[0] is None
            n, _, info = solve(t, rs, m+1, pure)
            assert n == m+1 and info['nodes'] == [(0,), (m+1,)]+[(1,)]*m
            require(t, rs, m+1, pure=pure)


if __name__ == '__main__':
    compare()
    for mode in (True, False):
        boundaries(mode)
        unequal(mode)
    columns()
    for size in range(1, 5):
        identical(size)
        mixed(size)
    print('empty syntax, loops, labels, unequal depths and repeated children OK')
    print('mixed discharge: exact budgets m=1,2 and typed probes m=1..4 OK')
