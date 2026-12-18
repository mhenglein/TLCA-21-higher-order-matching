"""Finite controls for mixed lists in order-five-j.tex. Python 3.9+."""
from itertools import product

from branch_sites import D, H, L, R, at, trees
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import read
from support import check_row
from two_calls import agree


def merge(a, b):
    if a == D or b == D:
        return a or b
    assert a[0] == b[0]
    return (a[0],) + tuple(merge(u, v) for u, v in zip(a[1:], b[1:]))


def proxy(tree):
    def replace(t, value):
        if t == D:
            return value
        return (t[0],) + tuple(replace(x, value) for x in t[1:])
    return (tree[0],) + tuple(replace(t, i+L) for i, t in enumerate(tree[1:]))


def use(t, xs):
    # Integer leaves in proxies are x's argument indices, not slot labels.
    while isinstance(t, tuple):
        value = xs[t[0]]
        if value < L:
            return value
        t = t[value-L+1]
    return t


def first_stop(tree, xs):
    while tree != D:
        slot = tree[0]
        if xs[slot] == D:
            return slot
        tree = tree[xs[slot]-L+1]
    return None


def mixed(arities):
    all_dark = trees(arities, inside=False)
    quiet = list(product(*((D, *range(L, L+s)) for s in arities)))
    rows = [xs for xs in product(*(range(s+2) for s in arities)) if xs.count(H) == 1]
    pairs = root = active = returns = later = 0
    for a, b in product(all_dark, repeat=2):
        if not (a and b and agree(a, b)):
            continue
        pairs += 1
        k = merge(a, b)
        assert k in all_dark
        x = k[0]
        p = proxy(k)
        for t in (a, b):
            for r in rows:
                if at(t, r) == H:
                    assert use(p, r) == H
                    returns += 1
        for q in quiet:
            hit = first_stop(k, q)
            if q[x] == D:
                assert use(p, q) == D and hit == x
                root += 1
            elif hit is None:
                assert use(p, q) == q[x]
                active += 1
            else:
                # The first missed slot in K is in a whole input path.
                assert hit in (first_stop(a, q), first_stop(b, q))
                assert use(p, q) == D
                later += 1
    print('arities, pairs, root miss, preserved, returns, later misses:',
          arities, pairs, root, active, returns, later)


def many():
    # Distinct shifts, one incoming edge per leaf and none at the centre.
    for q in (3, 6):
        cty = arrow(*([S]*q), o)
        yty = arrow(cty, o)
        term = lam([yty, yty, o], lambda y, w, a:
                   y(lam([S]*q, lambda *vs: vs[0](w(lam([S]*q, lambda *us: a))))))
        assert order(term.ty) == 5
        rows = []
        for i in range(q):
            def body(b, g):
                slots = [K(b)]*q
                slots[0] = I if i else K(g(I))
                if i:
                    slots[i] = I
                y = lam([cty], lambda c: c(*slots))
                w = lam([cty], lambda c: g(I) if i else b)
                return term(y, w, b)
            rows.append(lam([o, G], body))
            check_row(rows[-1], True)
        assert normal(pack(rows)) == normal(J)
        print('typed directed family and product:', q)


def boundary():
    # Two incoming edges to u. Exact preservation of all old projections
    # and one common returning proxy need not be available together.
    a = arrow(G, o)
    answer = lam([a, a, S, S, o], lambda l, r, h, k, z:
                 l(lam([S], lambda x: r(lam([S], lambda y: h(x(k(y(z)))))))))
    assert order(answer.ty) == 5
    rows = []
    for i in range(3):
        def body(b, g):
            w = lam([G], lambda d: d(K(d(I))))
            e = lam([G], lambda d: d(I))
            off = lam([G], lambda d: d(K(b)))
            return answer(*[(w, w, I, I, g(I)), (off, e, K(g(I)), I, b),
                            (e, off, I, K(g(I)), b)][i])
        rows.append(lam([o, G], body))
        check_row(rows[-1], True)
    assert normal(pack(rows)) == normal(J)
    for x, y in ((H, D), (L, H)):
        check_row(read(lambda b, g, p: [K(b), K(p), I][x]([K(b), K(p), I][y](b)), 1),
                  True)
    # All unary first-order functions made from b, the input, x and y.
    test = [(L, L), (D, L), (L, D), (H, D), (L, H)]
    vectors = {(i,)*len(test) for i in (D, L)}
    while True:
        n = len(vectors)
        for old, idx in product(tuple(vectors), (0, 1)):
            vectors.add(tuple(k if row[idx] == L else row[idx]
                              for k, row in zip(old, test)))
        if n == len(vectors):
            break
    assert not any(v[2] == L and v[-2:] == (H, H) for v in vectors)
    assert (L, D, D, H, H) in vectors
    print('typed two-incoming-edge example, closed unary profiles:', len(vectors))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    for arities in ((0, 1, 2), (2, 1, 1), (2, 2, 0)):
        mixed(arities)
    many()
    boundary()
    print('PASS')
