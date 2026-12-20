"""Four calls for two slots in §23.3, Python 3.9+.

Construct the typed requests, normalize the proposed witnesses, and
check smaller lengths at m = 2 by refining only demanded tree leaves.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial

from bounded_returns import G, P, arrow, b, g, lam, normal, o, order, validate
from lists_prepare import check, replace
from prefix_three import D, H as E, L, R, pair, right_orders, source, witness
from uniform import const

NAMES = ('A', 'C', 'U', 'V', 'W')


@lru_cache(None)
def request(m, tag, name):
    x, y = pair(m, tag)

    def body(c):
        def two(u, v):
            return c(*(u if i == x else v if i == y else R for i in range(m)))

        def guard(direction):
            return const(g(lam([o], lambda p: two(direction, const(p)))))

        def reverse(direction):
            return const(g(lam([o], lambda p: two(const(p), direction))))

        if name == 'A':
            t = two(guard(L), D)
        elif name == 'C':
            t = two(const(two(L, guard(R))), D)
        elif name == 'U':
            t = two(const(two(R, D)), reverse(L))
        elif name == 'V':
            t = two(const(two(R, D)), const(two(reverse(R), L)))
        else:
            assert name == 'W'
            t = two(const(two(R, E)), const(two(D, R)))

        skip = const(c(*([R]*m)))
        for k in reversed(range(m-2)):
            t = c(*(R if j in tag[:k] else const(t) if j == tag[k] else skip
                    for j in range(m)))
        return t

    u = lam([arrow(*([P]*m), o)], body)
    validate(u, {b, g})
    assert order(u.ty) == 4
    return u


def planted(m, tags):
    t = None
    for n in reversed(range(len(tags))):
        tag = tags[n]
        x, y = pair(m, tag)
        i, j, k, h = range(4*n, 4*n+4)

        def at(r, a, left, right):
            v = ((r, a), left, right)
            for s in reversed(tag):
                v = ((r, s), None, v)
            return v

        yi = ((i, y), None, None)
        xk = ((k, x), None, None)
        t = at(i, x, yi, at(j, x, yi, at(k, y, xk, at(
            h, y, xk, ((i, y), None, t)))))
    return t


def check_family(m):
    tags = tuple(permutations(range(m), m-2))
    t = planted(m, tags)
    d = 4 * len(tags)
    assert d == 2 * factorial(m)
    candidate = witness(m, d, t)
    assert order(candidate.ty) == 5
    seq = right_orders(t, d)
    for i, tag in enumerate(tags):
        x, y = pair(m, tag)
        assert [s[:m-1] for s in seq[4*i:4*i+4]] == [
            tag + (j,) for j in (x, x, y, y)]
        for name in NAMES:
            u = request(m, tag, name)
            check(candidate(u, b), 0, True)
            r = source(m, d, t, u)
            assert r == 4*i + (2 if name in ('U', 'V') else 0)
    print('arity', m, 'requests', len(tags)*5, 'tagged blocks', d)


def ask(d, filled, u):
    """A distinct ground marker for each still unexpanded tree address."""
    holes = [()]
    for a in sorted(filled):
        holes.extend([a+(0,), a+(1,)])
    holes = [p for p in holes if p not in filled]
    assert len(holes) == len(filled)+1

    def body(z, observer, *markers):
        q = replace(u, {b: z, g: observer})

        def read(addr, fs):
            if addr not in filled:
                return markers[holes.index(addr)]
            r, j = filled[addr]
            return fs[r][j](*(read(addr+(v,), fs) for v in range(2)))

        def go(fs):
            if len(fs) == d:
                return read((), fs)
            return q(lam([P, P], lambda *vs: go(fs+(vs,))))
        return go(())

    h, kids = normal(lam([o, G]+[o]*len(holes), body))[1]
    if h == 1:
        (h, kids), = kids
        if h == len(holes)+2:
            assert not kids
            return True
    if h >= 2:
        assert not kids
        return holes[h-2]
    return False


def smaller(d, names, stats):
    """A demanded marker cannot be left as b. Try every unused pair."""
    pairs = tuple(product(range(d), range(2)))
    supplies = [request(2, (), name) for name in names]

    def go(filled):
        stats['prefixes'] += 1
        demand = None
        for u in supplies:
            out = ask(d, filled, u)
            if out is False:
                stats['lost'] += 1
                return None
            if out is not True and demand is None:
                demand = out
        if demand is None:
            return filled
        seen = {filled[demand[:i]] for i in range(len(demand))}
        for pair in pairs:
            if pair not in seen:
                result = go({**filled, demand: pair})
                if result is not None:
                    return result
        stats['reject'] += 1
        return None

    found = go({})
    if found is not None:
        def tree(p):
            if p in found:
                return found[p], tree(p+(0,)), tree(p+(1,))
            return None
        t = witness(2, d, tree(()))
        for u in supplies:
            check(t(u, b), 0, True)
    return found


def small():
    totals = Counter()
    for n in range(len(NAMES)+1):
        for names in combinations(NAMES, n):
            stats = Counter()
            for d in range(5):
                if smaller(d, names, stats) is not None:
                    break
            else:
                raise AssertionError(names)
            totals[d] += 1
            if d == 4:
                assert set('ACVW').issubset(names)
    assert totals == {0: 1, 1: 10, 2: 10, 3: 9, 4: 2}
    print('subsets by least length', dict(totals))
    stats = Counter()
    for d in range(4):
        assert smaller(d, tuple('ACVW'), stats) is None
        print('ACVW through', d, dict(stats))
    assert stats == {'prefixes': 147, 'reject': 43, 'lost': 104}
    assert smaller(4, tuple('ACVW'), stats) is not None


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    small()
    for arity in (2, 3, 4):
        check_family(arity)
