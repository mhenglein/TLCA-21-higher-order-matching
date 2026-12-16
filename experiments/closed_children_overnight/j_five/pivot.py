"""Typed checks for pivot.md. Python >=3.9, standard library, run with -B."""
from collections import Counter
from itertools import product

from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read

P = arrow(o, o, o)
D = arrow(o, o, o, o)
C = arrow(D, S, o)
Y = arrow(C, D, o)
# 0 misses, 1 hits inside, 2+j projects at zero-based index j.
B, H, L, R, T = range(5)
OLD = [S, P, D, o]
NEW = [S, P, D, S, o, o]
BEFORE = [(L, L, L, B), (L, L, R, B), (B, R, T, B)]
SMALL = [(L, L, L, B, B, B), (L, L, R, B, B, B), (B, R, T, L, B, B)]


def slot(typ, entry, b, p):
    n = [o, S, P, D].index(typ)
    assert 0 <= entry <= n+1
    return lam([o]*n, lambda *args: (b, p, *args)[entry])


def source(y, w, u, x, z, e):
    # The same written z is used by both branches and the second call of c.
    return y(lam([D, S], lambda f, s:
                 u(x(f(s(w), s(w), e), f(e, e, s(e))))), z)


def transform(y, w, a, v, t, d, k, h, extra=(), defect=None):
    def routed(l, m, n):
        if defect == 'always left':
            return t(l, m, h)
        if defect == 'always right':
            return d(n)
        return v(t(l, m, k if defect == 'unused' else h), d(n))

    # At an unread leaf e uses its common auxiliary. On the right stop
    # it uses h. Each occurrence of e receives this SAME expression.
    e = v(t(k, k, h), h)
    gate = a if not extra else lam([o], lambda z: extra[0](a(extra[1](z))))
    return source(y, w, gate, v, lam([o]*3, routed), e)


def inside_answer(w, u, x, z, e):
    return u(x(z(w, w, e), z(e, e, e)))


def expand(y, w, u, x, z, e, defect=None):
    a = inside_answer(w, u, x, z, e)
    d = lam([o], lambda t: z(a, a, t))
    return transform(y, w, u, x, z, d, e, a, defect=defect)


def case(level, key, data, mode, defect=None):
    def body(b, g, p):
        y = lam([C, D], lambda c, z: g(I) if key == 2
                else c(z, lam([o], lambda v: c(z, K(v)))))
        w = (p if key else b) if level else g(I)
        types = NEW if mode in ('small', 'more', 'erase') else OLD
        assert len(data) == len(types) + 2*(mode == 'more')
        values = [slot(t, i, b, p) for t, i in zip(types, data)]
        if mode == 'original':
            return source(y, w, *values)
        if mode == 'inside':
            return inside_answer(w, *values)
        if mode == 'expanded':
            return expand(y, w, *values, defect=defect)
        extra = ()
        if mode == 'more':
            extra = [slot(S, i, b, p) for i in data[-2:]]
        if mode == 'erase':
            extra = (I, I)
        return transform(y, w, *values, extra=extra, defect=defect)
    return read(body, level)


def test_for(key, old):
    u, x, z, e = old
    if u == B:
        return None
    if u == H:
        return H, B, B, B, B, H
    if x == B:
        return None
    if x == H:
        return L, H, B, B, B, H
    if z == B:
        return None
    if x == L:
        if z == T and not e or z in (L, R) and not key:
            return None
        return L, L, z, B, B, H
    if z != H and not e:
        return None
    return L, R, B, L if z == T else H, B, H


def implements(actual, expected):
    assert len(actual) == len(expected)
    return all(i == j or i == H or j == B for i, j in zip(actual, expected))


def syntax():
    m = lam([Y, o]+OLD, source)
    n = lam([Y, o]+NEW, transform)
    e = lam([Y, o]+OLD, expand)
    assert [order(ty) for ty in (D, C, Y, J.ty, m.ty, n.ty, e.ty)] == [2, 3, 4, 4, 5, 5, 5]

    def depth(t):
        # In each closed abstraction the first two leading variables are globals.
        def heads(node):
            h, args = node
            ds = [heads(arg) for arg in args]
            return int(h < 2) + max((d for d, _ in ds), default=0), 1+sum(k for _, k in ds)
        return heads(normal(t)[1])

    assert depth(n)[0] == depth(m)[0] == 2 and depth(n)[1] > depth(m)[1]
    print('global depth and total heads', depth(m), depth(n))


def check():
    counts = Counter()
    good = []
    tests = set()

    def run(level, key, data, mode, yes=True, defect=None):
        term = case(level, key, data, mode, defect)
        check_row(term, yes)
        counts[defect or mode, yes] += 1
        if yes and (mode in ('small', 'more', 'erase') or not level):
            good.append(term)

    for key, (old, new) in enumerate(zip(BEFORE, SMALL)):
        run(0, key, old, 'original')
        run(0, key, new, 'small')
        run(0, key, old, 'expanded')
        run(0, key, new, 'erase')
        run(0, key, new + (old[0], old[0]), 'more')

    for key in range(2):
        for old in product(range(3), range(4), range(5), range(2)):
            test = test_for(key, old)
            run(1, key, old, 'original', test is not None)
            run(1, key, old, 'inside', test is not None)
            if test is None:
                continue
            u, x, z, e = old
            d = (B, H, H, H, L)[z]
            assert implements((u, x, z, d, e, H), test)
            tests.add((key, test))
            run(1, key, old, 'expanded')
    assert len(tests) == 14
    for key, t in sorted(tests):
        run(1, key, t, 'small')
        run(1, key, t, 'erase')
        run(1, key, t+(L, B if t[0] == H else L), 'more')
    for key in range(2):
        run(1, key, (B, B, B, B, B, H, H, B), 'more')
        run(1, key, (L, B, B, B, B, H, L, H), 'more')

    for wrong, bad in [
            ('always left', (L, R, B, H, B, H)),
            ('always right', (L, L, H, B, B, H))]:
        assert (0, bad) in tests
        run(1, 0, bad, 'small', False, wrong)
    # z selects its third argument on the left. Here f's third argument
    # is the transformed e (also a hit), so distinguish h from k directly
    # at the unused slot of the routing term.
    run(1, 0, (L, L, T, B, B, H), 'small', False, 'unused')
    products = 0
    for i in range(0, len(good), 4):
        assert normal(pack(good[i:i+4])) == normal(J)
        products += 1
    print('checks', sum(counts.values()), 'old hits', counts['expanded', True]-3,
          'tests', len(tests), 'products', products, 'mutations', 3)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    syntax()
    check()
