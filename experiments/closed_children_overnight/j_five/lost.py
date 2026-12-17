"""Check loss of older conflicts before any smaller before problem. See lost.md."""
from collections import Counter
from itertools import product

from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, Y, left, read, right
from support import check_row


ROW_A, ROW_C, ROW_T, ROW_W = range(4)  # Rows a, c, t, w of the note.
T = arrow(G, P, o)          # y takes a unary callback and a binary operation
E = arrow(S, S, o)


def word(fs, z):
    for f in reversed(fs):
        z = f(z)
    return z


def supplies(i, b, g):
    z, dead = K(b), K(K(b))

    def s(k):
        return (k(left, z), k(dead, K(k(right, I))), k(dead, I), k(dead, z))[i]

    def y(k, v):
        h = (lam([o], lambda x: v(x, b)), lam([o], lambda x: v(b, x)), z, z)[i]
        return k(h)

    def e(u, h):
        return (g(h), u(g(h)), g(u), g(I))[i]

    return lam([C], s), lam([G, P], y), lam([S, S], e)


def current(n, i, j, chosen):
    """Suffix past i of the s and j of the y calls, with fresh tags."""
    assert 0 <= i <= n and 0 <= j <= n and (j == 0 or i == n)

    def body(s, y, e, *values):
        xs = values[:i]
        us = values[i:2*i]
        hs = values[2*i:2*i+j]
        tags = values[2*i+j:]

        def second(old, uni, fresh):
            pos = len(fresh)
            if pos == n:
                return e(lam([o], lambda x: word(uni, x)),
                         lam([o], lambda x: word(fresh, x)))
            v = lam([o, o], lambda a, d: tags[pos](old[chosen[pos]](a, d)))
            return y(lam([S], lambda h: second(old, uni, fresh+(h,))), v)

        def first(old, uni):
            if len(old) == n:
                return second(old, uni, hs)
            return s(lam([P, S], lambda x, u: first(old+(x,), uni+(u,))))
        return first(xs, us)

    return lam([Y, T, E]+[P]*i+[S]*(i+j+n), body)


def instantiate(t, n, i, j, row, b, g, tags):
    z, dead = K(b), K(K(b))
    x = (left, right, dead, dead)[row]
    u = (z, I, I, z)[row]
    h = (I, I, z, z)[row]
    return t(*supplies(row, b, g), *([x]*i+[u]*i+[h]*j), *tags)


def trace(t, n, i, j, k):
    expr = lam([o, G]+[S]*n, lambda b, g, *a: instantiate(t, n, i, j, k, b, g, a))
    head, args = normal(expr)[1]
    assert head == 1
    (h, args), = args
    labels = []
    while 2 <= h < n+2:
        labels.append(h-2)
        (h, args), = args
    assert (h, args) == (n+2, ())
    return labels


def prefixes():
    assert [order(t) for t in (P, S, C, Y, T, E, J.ty, arrow(Y, T, E, o))] == [
        2, 2, 3, 4, 4, 3, 4, 5]
    stats = Counter()
    for n in range(1, 7):
        cuts = [(i, 0) for i in range(n)]+[(n, j) for j in range(n+1)]
        for i, j in cuts:
            for chosen in (list(range(n)), [0]*n):
                t = current(n, i, j, chosen)
                assert order(t.ty) == 5
                tests = []
                for k in range(4):
                    expect = list(range(j, n)) if k in (ROW_A, ROW_C) else []
                    assert trace(t, n, i, j, k) == expect
                    stats['traces'] += 1

                    def test(cut):
                        def run(b, g, p):
                            tags = [K(b) if cut == r else I for r in range(n)]
                            return instantiate(t, n, i, j, k, b, g, tags)
                        return read(run, 0)

                    row = test(None)
                    tests.append(row)
                    check_row(row, True)
                    stats['rows'] += 1
                    if i == n:
                        for r in range(j, n):
                            check_row(test(r), r not in expect)
                            stats['deletions'] += 1
                if i == j == 0:
                    assert normal(pack(tests)) == normal(J)
                    stats['products'] += 1
    assert stats == {'traces': 384, 'rows': 384, 'products': 12, 'deletions': 448}
    print('stages and products', dict(stats))


def critical():
    """The callback stays good. Cutting v retains g and destroys its argument."""
    count = 0
    for k, v, head in product((ROW_A, ROW_C), range(3), (False, True)):
        def run(b, g, p):
            _, y, _ = supplies(k, b, g)
            visible = lam([S], lambda h: p) if head else g
            return y(visible, (K(K(b)), left, right)[v])
        check_row(read(run, int(head)), head or v == k+1)
        count += 1
    rows = []
    for k in range(4):
        def run(b, g, p):
            _, _, e = supplies(k, b, g)
            return e(I, I)
        row = read(run, 0)
        check_row(row, True)
        rows.append(row)
    assert normal(pack(rows)) == normal(J)
    print('one call', count, 'short solution', len(rows), 'and product')


def relations():
    # Left: miss, green, pin. Right: miss or pin.
    def related(i, j):
        return not (i and j)
    ground = [(x, z) for x in range(3) for z in range(2) if related(x, z)]
    assert len(ground) == 4
    lefts = list(product(range(3), repeat=3))
    rights = list(product(range(2), repeat=2))

    def unary(h, u):
        return all(related(h[x], u[z]) for x, z in ground)

    assert unary((0, 1, 2), (0, 1))
    assert unary((0, 1, 2), (0, 0))
    assert unary((0, 0, 0), (1, 1))
    total = 0
    for h, u in product(lefts, rights):
        if unary(h, u):
            total += 1
            assert related(int(h[2] == 2), u[0])   # e_t and erased e_c
    # s_t k nonzero forces the inner and then outer k at c to be zero.
    for start, inner, result in product(range(3), range(2), range(2)):
        if related(start, inner) and (not unary((0, 1, 2), (inner, inner))
                                     or related(start, result)):
            assert related(start, result)

    # Equal whenever both ground holes are visible.
    def agree(i, j):
        return not (i and j) or i == j

    rel = [(x, z) for x in range(3) for z in range(3) if agree(x, z)]

    def slot(i, x, y):
        return (0, x, y)[i]

    pairs = {(i, j) for i, j in product(range(3), repeat=2)
             if all(agree(slot(i, x, y), slot(j, u, v))
                    for (x, u), (y, v) in product(rel, repeat=2))}
    assert pairs == set(product(range(3), repeat=2)) - {(1, 2), (2, 1)}
    assert all(agree(x, 0) and agree(0, u) for x, u in product(range(3), repeat=2))
    print('unary pairs for moving', total, 'quiet binary pairs for shared reads', len(pairs))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    relations()
    critical()
    prefixes()
