"""Fixed outer siblings, with actual siblings on the fresh call. Python 3.9+."""
from collections import Counter
from itertools import combinations_with_replacement, product

from ray import branch, node, path_tests, profiles
from replay import I, K, S, arrow, lam, normal, o, order
from rows import P, at, left, read, right
from siblings import (D, GROUPS, H, L, R, SIMPLE, UNIVERSE, WIDTHS,
                      combine, compatible, forces, fresh, get, probe,
                      profile, table)
from support import check_row


def scan(group, ys):
    current = [(y, c) for y in ys for c in group if get(y, c)]
    path = ()
    while True:
        active = [(y, t) for y, t in current if isinstance(t, tuple)]
        if not active:
            return path
        i = active[0][1][0]
        assert all(u[0] == i for _, u in active)
        answers = {probe(y, path, i) for y, _ in active}
        assert D not in answers
        if not answers - {H}:
            return path
        j, = answers - {H}
        current = [(y, arms[j-2]) for y, (_, arms) in active]
        path += ((i, j),)
        # Some original sibling assignment transmits z up to here.
        assert any(get(y, branch(path, D, WIDTHS, H)) == D and
                   get(y, branch(path, H, WIDTHS, H)) == H for y in ys)


def varying():
    ys = list(map(table, profiles(True))) + [UNIVERSE]
    data = {y: profile(y) for y in ys}
    stats = Counter()
    for x, z in combinations_with_replacement(ys, 2):
        if not all(data[z][2].get(k, j) == j for k, j in data[x][2].items()):
            continue
        stats['pairs'] += 1
        if not compatible(data[x], data[z]):
            stats['additional'] += 1
        for group in GROUPS:
            path = scan(group, (x, z))
            v = path_tests(path, None, WIDTHS)
            need = forces(sum(at(*a) for a in v))
            # The outer supply must meet the one artificial obligation.
            assert need <= x or need <= z
            if not need <= x or not need <= z:
                stats['outer change'] += 1
            for t, c in product({x, z}, group):
                if get(t, c):
                    for a in v:
                        fresh(t, c, a, path)
                        stats['reuse'] += 1
    print('active probes', dict(stats))
    assert stats == {"pairs": 2831, "reuse": 226366, "additional": 1476, "outer change": 1492}


def small():
    def y(c, d):
        return c(lam([o, o], lambda l, r: d(l)))
    raw = lam([SIMPLE, S], y)
    for change in (False, True):
        def row(b, g, p):
            # First nested c ignores its saved argument at the earlier entry.
            def later(big):
                return raw(lam([P], lambda f: combine(big, f, p, True)(p, b)), I)
            return raw(lam([P], later), I if change else K(b))
        check_row(read(row, 1), change)

    def guard(b, g, p, mode):
        # P(l,r) = h b, where h is a hit. Deleting h to I loses p.
        old = K(p)
        fixed = b
        return fixed if mode == 'delete' else old(b if mode == 'direct' else fixed)
    for mode in ('delete', 'direct', 'both'):
        check_row(read(lambda *args: guard(*args, mode), 1), mode != 'delete')

    def transmitted(side, wanted):
        return normal(lam([o]*3, lambda b, l, r: (left, right, K(K(b)))[side](l, r))) == \
            normal(lam([o]*3, lambda b, l, r: (l, r)[wanted]))
    assert [[transmitted(s, i) for i in range(2)] for s in range(3)] == [
        [True, False], [False, True], [False, False]]
    print('saved miss, unary guard and two-hole obstruction passed')


ACTIVE = arrow(P, S, S, o)
HEAD = arrow(ACTIVE, SIMPLE, SIMPLE, S, o)


def large():
    def arg(b):
        return lam([P], lambda f: f(b, b))

    def supplied(a):
        def send(c, d, e, u):
            first, second = (d, e) if a else (e, d)
            return c(left if a else right, lam([o], lambda z: first(K(K(z)))),
                     lam([o], lambda z: second(K(K(u(z))))))
        return lam([ACTIVE, SIMPLE, SIMPLE, S], send)

    def body(y, c, d, e, u, b, z, edited):
        if not edited:
            return y(c, d, e, u)

        def outer(big, h, k):
            def inner(f, s, t):
                return c(combine(big, f, z, True),
                         lam([o], lambda x: s(h(x))),
                         lam([o], lambda x: t(k(x))))
            return y(lam([P, S, S], inner), d, e, u)
        return y(lam([P, S, S], outer), arg(b), arg(b), I)

    n = 0
    assert order(HEAD) == 4
    for edited in (False, True):
        test = lam([HEAD, ACTIVE, SIMPLE, SIMPLE, S, o, o],
                   lambda *xs: body(*xs, edited))
        assert order(test.ty) == 5
        for a in (True, False):
            def before(b, g, p):
                def c(f, s, t):
                    if a:
                        return s(g(lam([o], lambda x: t(f(x, b)))))
                    return t(g(lam([o], lambda x: s(f(b, x)))))
                return test(supplied(a), lam([P, S, S], c), arg(b), arg(b), I, b, b)
            check_row(read(before, 0), True)
            n += 1

        for early in (True, False):
            def inside(b, g, p):
                d = lam([P], lambda f: b) if early else arg(b)
                c = lam([P, S, S], lambda f, s, t: p if early else s(f(p, b)))
                return test(supplied(True), c, d, arg(b), I, b, p)
            check_row(read(inside, 1), True)
            n += 1
    print('larger active callback, typed', n)


def one_slot():
    # The oldest guard may hit even at a query whose endpoint is b.
    total = 0
    for u, v, end, a, i in product(range(3), range(3), range(4), range(4), range(2)):
        def result(l, r):
            t = (0, 1, l, r)[end]
            for j in (v, u):
                t = (D, H, t)[j]
            return t
        actual = result(int(i == 0), int(i == 1))
        fixed = (0, 1, int(i == 0), int(i == 1))[end]
        assert actual == result(fixed, fixed)
        if a in (L, R) and not result(1, 1):
            continue

        def row(b, g, p):
            f = (K(K(b)), K(K(p)), left, right)[a]
            x, y = (p, b) if i == 0 else (b, p)
            old, younger = [(K(b), K(p), I)[j] for j in (u, v)]

            def query(l, r):
                return old(younger((b, p, l, r)[end]))

            fixed_term = (b, p, f(x, p), f(p, y))[end]
            return f(query(fixed_term, fixed_term), query(fixed_term, fixed_term))
        expected = a == H or (a >= L and result(1, 1) and
                                (a != end or end >= L and a == i + 2 or u != L or v != L))
        check_row(read(row, 1), expected)
        total += 1
    print('factored single-slot tests', total)


if __name__ == '__main__':
    small()
    large()
    one_slot()
    varying()
