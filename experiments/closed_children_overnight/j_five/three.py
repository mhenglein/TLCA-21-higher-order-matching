"""Small controls for three.md. Run with Python 3.9+ without -O."""
from itertools import product
from _powers import a, c, power
from _three import X, Y, decide, empty, modify, word
from replay import G, I, K, S, arrow, lam, normal, o, order


def observers():
    y = lam([G], lambda d: d(I))
    w = lam([G], lambda d: d(K(d(I))))
    r = lam([G], lambda d: d(lam([o], lambda u: d(K(u)))))

    def numeral(n):
        def run(d, x, z):
            for _ in range(n):
                z = x(z)
            return z
        return lam([G, S, o], run)

    def pair(ty, weak):
        f = lam([ty, S, S, o], lambda d, x, k, u: x(k(k(u))) if weak else x(k(u)))
        g = lam([ty, S, S, o], lambda d, x, k, u: x(k(x(u))))
        return f, g

    p, q = pair(G, False)
    e, _ = pair(G, True)
    D = arrow(S, S, o)
    u = lam([D], lambda d: d(I, I))
    v = lam([D], lambda d: d(K(d(I, I)), I))
    t = lam([D], lambda d: d(I, K(d(I, I))))
    b = lam([D], lambda d: d(lam([o], lambda a0: d(K(a0), I)), I))
    assert all(order(f.ty) == 4 for f in (y, w, r, u, v, t, b, p, q, e, numeral(0)))

    # One inner call captures f from the outer callback. In the other
    # term f itself is used twice.
    z = lam([y.ty], lambda h: h(lam([S], lambda f:
            h(lam([S], lambda k: c(f(k(a))))))))
    assert order(z.ty) == 5
    assert (normal(z(y)), normal(z(w))) == (normal(c(a)), normal(power(3, a)))
    direct = lam([y.ty], lambda h: h(lam([S], lambda f: c(f(f(a))))))
    assert (normal(direct(y)), normal(direct(r))) == (normal(c(a)), normal(power(3, a)))
    # When y,w see one rigid X in a direct callback, G keeps it once
    # or twice. Test every position through a small prefix length.
    for i in range(6):
        for j in range(6):
            def step(f):
                body = a
                for _ in range(j):
                    body = f(body)
                body = X(body)
                for _ in range(i):
                    body = f(body)
                return body
            d = lam([S], step)
            assert (word(y(d)), word(w(d))) == ('X', 'XX' if i == 0 and j else 'X')

    probes = [
        ((y,), (y,), 'NO'), ((y,), (w,), 'YES'), ((w,), (y,), 'NO'),
        ((y,), (r,), 'YES'), ((w,), (r,), 'NO'), ((r,), (w,), 'NO'),
        ((u,), (t,), 'YES'), ((u,), (v,), 'YES'), ((u,), (b,), 'YES'),
        ((p,), (q,), 'NO'), ((e,), (q,), 'NO'), ((p, e), (q, q), 'NO'),
        ((w, e), (w, q), 'NO'), ((y, p), (r, q), 'YES'),
        ((numeral(0),), (numeral(2),), 'YES'),
        ((numeral(2),), (numeral(0),), 'YES'),
        ((numeral(1),), (numeral(2),), 'NO'),
        ((numeral(1),), (numeral(3),), 'YES'),
        ((numeral(2),), (numeral(1),), 'NO'),
    ]
    success = tests = 0
    cases = set()
    for fs, gs, expected in probes:
        stats = {}
        result, witness = decide(fs, gs, stats)
        assert result == expected
        assert stats['small']
        tests += stats['tests']
        cases.add((stats['method'], stats['weak'], stats['strong']))
        if expected == 'YES':
            success += 1
            assert order(witness.ty) == 5
            assert normal(witness(*fs)) == normal(c(a))
            assert normal(witness(*gs)) == normal(power(3, a))
        else:
            assert witness is None
    assert ('complete finite test', True, True) in cases
    assert ('complete finite test', True, False) in cases
    assert ('complete finite test', False, False) in cases
    assert {m for m, _, _ in cases} >= {'nested double', 'direct repeat', 'core', 'zero split'}

    # A wide supplementary input shared on both sides. A human could
    # simply remove it. The general arity check is conservative.
    same = lam([arrow(S, S, S, o)], lambda d: d(I, I, I))
    for f, g, outcome in ((e, q, 'UNKNOWN'), (p, q, 'NO'), (numeral(1), numeral(2), 'NO')):
        wide = {}
        assert decide([same, f], [same, g], wide) == (outcome, None)
        assert not wide['small']
    try:
        decide([y], [w], cap=1)
        raise AssertionError('resource limit ignored')
    except RuntimeError as ex:
        assert 'budget exceeded' in str(ex)
    return len(probes), success, tests


def segments():
    # Use actual pure globals to implement the two guards and doubling.
    # Exercise both selected arms of two binary heads. Compare with
    # explicit substitution of the expanded words on each side.
    p = lam([S, S, o], lambda x, y, z: x(y(z)))
    e = lam([S, S, o], lambda x, y, z: x(y(y(z))))
    q = lam([S, S, o], lambda x, y, z: x(y(x(z))))
    d1 = lam([S, o], lambda x, z: x(z))
    d2 = lam([S, o], lambda x, z: x(x(z)))
    rules = [
        ('guard', p, q, 'XY', 'XYX', lambda env, f, g, z: env[0](f, g, z)),
        ('guard', e, q, 'XYY', 'XYX', lambda env, f, g, z: env[0](f, g, z)),
        ('double', d1, d2, 'XY', 'XYXY', lambda env, f, g, z: env[0](f, z)),
    ]

    def selector(n, mark):
        def go(l, r):
            z = (l, r, Y(a))[n]
            return X(z) if mark else z
        return lam([o, o], go)

    choices = [selector(i, b) for i in range(3) for b in (0, 1)]
    checked = 0
    for i, j, u, v in product((0, 1), (0, 1), choices, choices):
        # Path X here denotes the first binary head, Y the second.
        # Literal letters are used only to make exit arms observable.
        def node(h, k, rest, mark):
            off = (mark, (empty,))
            return h, (off, rest) if k else (rest, off)
        tree = node(0, i, node(1, j, (2, ((3, (empty,)),)), 3), 2)
        for mode, f, g, lhs, rhs, op in rules:
            for supply, expansion in ((f, lhs), (g, rhs)):
                val = X(Y(a))
                for h in reversed(expansion):
                    if h == 'X':
                        val = u(X(a), val) if i else u(val, X(a))
                    else:
                        val = v(Y(a), val) if j else v(val, Y(a))
                got = modify(tree, (u, v, X, Y), a, (supply,), ((), (i, j), mode, op))
                assert normal(got) == normal(val)
                checked += 1
    return checked


def polynomial():
    # A callback d is fed the result of another occurrence of d at
    # the same slot type. Check the square, product and exit formulas.
    D = arrow(S, S, o, o)
    outer = lam([D, S, S, o], lambda d, f, g, z:
                d(lam([o], lambda r: d(f, g, r)), g, z))
    assert order(outer.ty) == 4
    total = 0
    for i, j in product(range(5), repeat=2):
        def repeat(s, n, z):
            for _ in range(n):
                z = s(z)
            return z

        def tree(s, t, z):
            return repeat(s, i, repeat(t, j, z))
        d = lam([S, S, o], tree)
        assert word(outer(d, X, Y, a)) == ('X'*i+'Y'*j)*i+'Y'*j
        # f discards its input, while the callback ignores this
        # change when i is zero.
        assert word(outer(d, K(X(a)), Y, a)) == ('X' if i else 'Y'*j)
        assert word(outer(d, X, K(Y(a)), a)) == ('X'*i+'Y' if j else 'X'*(i*i))
        total += 3
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    n, yes, count = observers()
    print(f'PASS {n} closed problems, {yes} witnesses, {count} candidate tests, '
          f'{segments()} expansions, {polynomial()} products and exits')
