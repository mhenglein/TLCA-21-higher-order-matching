"""Test the projection hypothesis, first non-pass and deletion in §23.3.

Use arbitrary first-argument dependence, including captured ground
variables and uses of the observer. Python 3.9+.
"""
from collections import Counter
from itertools import permutations, product

from bounded_returns import G, I, P, arrow, b, fst, g, lam, normal, o, p, validate
from lists_prepare import check, replace
from prefix_checks import words
from prefix_orders import H, M, PASS, chain, solve_tables
from prefix_three import source
from uniform import const

C = arrow(P, P, o)


def fields(c):
    def guard(x, y):
        return const(g(lam([o], lambda v: c(x(v), y(v)))))

    return (fst, const(b), const(g(I)), const(c(fst, fst)),
            lam([o, o], lambda u, _: c(const(u), fst)),
            lam([o, o], lambda u, _: c(fst, const(u))),
            guard(lambda _: fst, const), guard(const, lambda _: fst),
            lam([o, o], lambda u, _: g(lam([o], lambda v: c(const(u), const(v))))))


def response(y, v):
    t = chain(2, 1, tuple((0, j) for j in v))
    raw = lam([o, G, o], lambda z, h, a: t(replace(y, {b: z, g: h}), a))
    nf = normal(raw)[1]
    status = {(2, ()): PASS, (1, ((3, ()),)): H}.get(nf, M)
    check(t(y, b), 0, status == H)
    check(t(y, p), 1, status == PASS)
    return status


def pool():
    for i, j in product(range(9), repeat=2):
        y = lam([C], lambda c: c(fields(c)[i], fields(c)[j]))
        validate(y, {b, g})
        statuses = {v: response(y, v) for v in words(range(2))}
        assert statuses[()] == PASS
        for v, x in statuses.items():
            for n in range(len(v)):
                a = statuses[v[:n]]
                assert a == PASS or x != PASS
                assert a != H or x == H
        stable = all(statuses[v[:1]] != M or x != H for v, x in statuses.items())
        yield y, statuses, stable


def tree(path):
    t = None
    for pair in reversed(path):
        t = (pair, t, None)
    return t


def first(statuses, path):
    seen = {}
    for r, j in path:
        v = seen.get(r, ())
        if j not in v:
            v += (j,)
            seen[r] = v
            if statuses[v] != PASS:
                return r, v, statuses[v]
    return None, (), PASS


def positions(path):
    times = {}
    for t, (i, j) in enumerate(path):
        row = times.setdefault(i, {})
        row.setdefault(j, t)
    return {i: (tuple(q), tuple(q.values())) for i, q in times.items()}


def limits(statuses, v, times):
    a = bnd = float('inf')
    for end, t in enumerate(times, 1):
        x = statuses[v[:end]]
        if x != PASS:
            a = min(a, t)
        if x == H:
            bnd = min(bnd, t)
    return a, bnd


def compress(path, guarded):
    """First possible position of each step, with at most one block per order."""
    keep = {}
    for i, (v, times) in positions(path).items():
        for j, t in zip(v, times):
            r = v[0]
            keep[r, j] = min(t, keep.get((r, j), t))
    binders = sorted({r for r, j in keep}, key=lambda r: guarded.get(r, float('inf')))
    result = sorted((t, binders.index(r), j) for (r, j), t in keep.items())
    return len(binders), tuple((i, j) for t, i, j in result)


def samples():
    for d in range(3):
        for path in words(tuple(product(range(d), range(2)))):
            yield d, path
    for order in permutations(range(3)):
        for bits in ((0, 1, 0), (1, 1, 0), (0, 1, 1)):
            path = tuple(zip(order, bits))
            for seq in (path, reversed(path)):
                yield 3, path + tuple((r, 1-j) for r, j in seq)
    # Repeat slots, use more blocks than partial orders and reverse binders.
    path = ((1, 0), (4, 1), (2, 1), (3, 0), (1, 1), (0, 0), (0, 1), (4, 0))
    for seq in (path, tuple(reversed(path)), path+path):
        yield 5, seq


def checks():
    tests = list(pool())
    hist = Counter()
    for d, path in samples():
        credits = {}
        guarded = {}
        yes = []
        direct = []
        times = positions(path)
        t = chain(2, d, path)
        for y, statuses, stable in tests:
            r, v, x = first(statuses, path)
            actual = source(2, d, tree(path), y)
            hit = actual is not None
            check(t(y, b), 0, hit)
            if stable:
                assert hit == (x == H)
            hist[stable, hit] += 1
            if hit:
                assert r == actual and credits.setdefault(v, r) == r
                a, end = limits(statuses, *times[r])
                assert end < float('inf')
                assert all(end < limits(statuses, *times[i])[0] for i in times if i != r)
                if a < end:
                    assert guarded.setdefault(v[0], r) == r
                    assert len(times[r][0]) == 2
                    assert all(end < times[i][1][0] for i in times if i != r
                               and times[i][0][0] == v[0])
                yes.append(y)
                if stable:
                    direct.append((y, statuses))
        keep = sorted(set(credits.values()))
        assert len(keep) <= min(4, len(yes))
        short = chain(2, len(keep), tuple((keep.index(r), j) for r, j in path if r in keep))
        k, pair = compress(path, guarded)
        assert k <= 2
        two = chain(2, k, pair)
        for y in yes:
            check(short(y, b), 0, True)
            check(two(y, b), 0, True)
        h, w = solve_tables(2, [status for _, status in direct])
        assert h <= min(d, 2)
        by_table = chain(2, h, w)
        for y, _ in direct:
            check(by_table(y, b), 0, True)
        hist['delayed groups', len(guarded)] += 1
    assert hist == {(True, False): 4035, (True, True): 3005, (False, False): 1182,
                    (False, True): 688, ('delayed groups', 1): 55,
                    ('delayed groups', 0): 45, ('delayed groups', 2): 10}
    print('stable test, hit and delayed groups', hist)


def change():
    # The second block just calls back on L,L at its second slot.
    # Restarting the older block instead loses the current pin.
    y = lam([C], lambda c: c(fields(c)[6], fields(c)[3]))
    assert response(y, (0,)) == M and response(y, (0, 1)) == H
    try:
        solve_tables(2, [{v: response(y, v) for v in words(range(2))}])
    except ValueError as err:
        assert str(err) == 'expected stable responses'
    else:
        raise AssertionError('stable solver accepted an unstable table')
    for i, j in ((0, 1), (1, 0)):
        path = ((i, 0), (j, 1), (i, 1))
        check(chain(2, 2, path)(y, b), 0, i < j)
    print('same read order, opposite binder order changes the hit')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    change()
    checks()
