"""Checks for positive.md. Normal forms use the separate evaluator in check.py."""
from itertools import product
from _positive import frontier, search, tables
from _powers import a, b, c, columns, domains, hit, menus, miss, power, row
from replay import G, I, K, S, Term, arrow, lam, normal, o, order


z = Term(o, 'z')
u = Term(S, 'u')
wrapped = (0, 1)


def params(fs, gs):
    return [(columns(f.ty), tuple(domains(d) for d in domains(f.ty)),
             (normal(f)[1], normal(g)[1])) for f, g in zip(fs, gs)]


def escape():
    f = lam([G], lambda d: d(I))
    g = lam([G], lambda d: d(K(d(I))))
    w = lam([G], lambda d: d(K(d(c))))
    fs, gs = (f, w), (g, w)
    big = lam([f.ty, w.ty], lambda y, v: v(lam([S], lambda x: y(lam([S], lambda s: x(s(a)))))))
    small = lam([f.ty, w.ty], lambda y, v: y(lam([S], lambda s: c(s(a)))))
    assert order(big.ty) == order(small.ty) == 5
    rows = []
    for t, pair in enumerate((fs, gs)):
        assert normal(big(*pair)) == normal(small(*pair)) == normal(power(t+1, a))
        part = (row(t, (), 'z', (hit,)), row(t, (1,)*(t+1), 'a', (wrapped,)))
        assert tuple((0, x) for x in part) in menus(columns(w.ty), normal(w)[1],
                                                   row(t, (0,)*(t+1), 'a', ()))
        for arg, expected in ((K(z), z), (u, u(u(a)) if t else u(a))):
            assert normal(pair[0](lam([S], lambda s: arg(s(a))))) == normal(expected)
        rows.extend(part)
    ops, inc = tables(fs, gs, 1, 2, 12000)
    assert all(op[1] == (0, 0) and op[3][0] == op[3][1] for op in ops)
    cut = (1,), tuple(rows)
    assert cut not in search(params(fs, gs), [cut], (1, 2), ops, inc, 12000, {})
    data = {}
    answers = frontier(fs, gs, 1, 2, data)
    assert set(answers) == {(1, 2)}
    print('escape: exact cut has no derivation, closed pair wins', data[1, 2])
    return f, g, w


def release():
    # Different heads after a positive diagonal prefix. The F leaf
    # can be released at 1, but cannot be released with limit 2.
    f = lam([G], lambda d: c(d(I)))
    g = lam([G], lambda d: c(a))
    fs, gs = (f,), (g,)
    rs = (row(0, (0,), 'z', (hit,)), row(1, (0,), 'a', (miss,)),
          row(1, (0,), 'a', ((0, 0),)))
    node = (1,), rs
    for y, entry, expected in ((f, K(z), c(z)), (g, K(b), c(a)), (g, I, c(a))):
        assert normal(y(lam([S], lambda s: entry(a)))) == normal(expected)
    ops, costs = tables(fs, gs, 2, 2, 12000)
    for left in (1, 2):
        wins = search(params(fs, gs), [node], (left, 2), ops, costs, 12000, {})
        assert (node in wins) == (left == 1)
        if left == 1:
            for y, entry in ((f, K(z)), (g, K(b)), (g, I)):
                assert normal(wins[node]((y,), (entry,))) == normal(c(a))

    # A used slot can also change a projection into a constant if
    # its prefix takes the whole limit. Keep the enclosing leaf free.
    y = lam([G, G], lambda d, e: d(lam([o], lambda x: e(K(x)))))
    d = lam([S], lambda s: s(z))
    total = 0
    for lim in range(1, 6):
        original = lam([S], lambda s: power(lim, s(b)))
        assert normal(y(d, original)) == normal(power(lim, z))
        for t in (0, 1):
            parent = row(t, (0,)*lim, 'z', (hit,))
            expected = ((0, row(t, (1,), 'z', (hit, wrapped))),
                        (1, row(t, (0,)*lim, 'z', (miss, hit))))
            assert expected in menus(columns(y.ty), normal(y)[1], parent)
            for short in range(lim+1):
                revised = lam([S], lambda s: power(lim-short, a))
                assert normal(y(d, revised)) == normal(power(lim-short, a))
                total += 1
        # A shorter release could delete a necessary c after the endpoint.
        h = lam([G], lambda e: e(K(c(a))))
        keep = lam([S], lambda s: power(lim-1, s(b)))
        bad = lam([S], lambda s: power(lim-1, a))
        assert normal(h(keep)) == normal(power(lim, a)) != normal(h(bad))
    print('leaf: changed cut,', total, 'restorations and 5 shorter failures')
    return total


def extract():
    # A common x and a binary selector, repeated x after that selector.
    # Test the two smaller closed bodies of section 4 by direct normalization.
    binary = arrow(o, o, o)

    def supply(m, r, arm):
        def expr(d, x, h, v):
            term = v
            for _ in range(r-1):
                term = x(term)
            term = power(m, term)
            return x(h(term, a) if not arm else h(a, term))
        return lam([G, S, binary, o], expr)

    total = 0
    for arm, m, n, r, s in product(range(2), range(3), range(3), range(1, 4), range(1, 4)):
        if (m, r) == (n, s):
            continue
        fs = supply(m, r, arm), supply(n, s, arm)
        pick = lam([o, o], lambda *vs: vs[arm])
        dummy = lam([S], lambda y: a)
        if m == n:
            zed = lam([fs[0].ty], lambda y: y(dummy, c, pick, a))
            answer = m+r, n+s
        else:
            zed = lam([fs[0].ty], lambda y: c(y(dummy, I, pick, a)))
            answer = m+1, n+1
        assert order(zed.ty) == 5 and answer[0] != answer[1]
        for y, k, l, bound in zip(fs, answer, (m, n), (r, s)):
            assert 1 <= k <= l+bound
            assert normal(zed(y)) == normal(power(k, a))
            # x surrounds the selector. Use the true order in this test.
            assert normal(y(dummy, u, pick, a)) == normal(u(power(l, iterate(u, bound-1, a))))
        total += 1
    print('extraction:', total, 'positive unequal pairs inside the promised bounds')
    return total


def iterate(f, k, x):
    for _ in range(k):
        x = f(x)
    return x


def closed(f, g, w):
    def numeral(k):
        return lam([G, S, o], lambda d, x, base: iterate(x, k, base))

    def prefixed(k):
        return lam([G], lambda d: power(k, d(I)))

    total = printed = 0

    def verify(fs, gs, p, q, expected):
        nonlocal total, printed
        solutions = frontier(fs, gs, p, q)
        assert set(solutions) == set(expected)
        for (i, j), term in solutions.items():
            assert order(term.ty) == 5 and i != j
            assert normal(term(*fs)) == normal(power(i, a))
            assert normal(term(*gs)) == normal(power(j, a))
            printed += 1
        total += 1

    for m, n in product(range(1, 4), repeat=2):
        verify([numeral(m)], [numeral(n)], 1, 2, [(1, 2)] if (m, n) == (1, 2) else [])
    for m, n in product(range(5), repeat=2):
        # For these inputs every nonempty unequal output uses a prefix pair.
        # Zero on one side requires a diagonal unit for positivity.
        e = int(min(m, n) == 0)
        for p, q in ((1, 2), (4, 4), (5, 6)):
            want = [(m+e, n+e)] if m != n and m+e <= p and n+e <= q else []
            verify([prefixed(m)], [prefixed(n)], p, q, want)
    verify([prefixed(1), prefixed(4)], [prefixed(3), prefixed(2)], 5, 5, [(1, 3), (4, 2)])
    for x, y in product((f, g), repeat=2):
        want = [(1, 2)] if x is f and y is g else [(2, 1)] if x is g and y is f else []
        verify([x], [y], 2, 2, want)
    verify([f, w], [g, w], 1, 2, [(1, 2)])
    verify([f], [g], 1, 3, [(1, 2)])
    print('closed:', total, 'rectangles,', printed, 'printed witnesses')
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    examples = escape()
    print('PASS:', release(), 'restorations,', extract(), 'count tests,', closed(*examples), 'rectangles')
