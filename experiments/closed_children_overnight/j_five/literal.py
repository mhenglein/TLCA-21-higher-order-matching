"""Checks for literal.md. Small typed terms and a separate vector closure."""
from itertools import combinations, product
from _literal import START, columns, decide, menus, state, tuples
from replay import G, I, K, S, Term, arrow, lam, normal, o, order


a, b, z = (Term(o, s) for s in 'abz')
c, h = (Term(S, s) for s in 'ch')
words = {'a': a, 'z': z, 'ca': c(a), 'cz': c(z), 'ha': h(a), 'hz': h(z)}
slots = (K(b), K(z), I, h)
P = arrow(o, o, o)
H = arrow(S, S, o)
D = arrow(P, o, o)


def term(r, x):
    if r == 0:
        return (b, z)[x]
    if r == 1:
        return slots[x]
    if x < 2:
        return lam([o]*r, lambda *vs: (b, z)[x])
    return lam([o]*r, lambda *vs: (I, h)[x % 2](vs[x//2-1]))


def examples():
    # Each callback family is instantiated after the old entries x:S and p:o.
    def supply1(f, g):
        return f(lam([o], lambda u: g(K(u))))

    def supply2(f):
        return f(lam([o], lambda u: f(K(c(u)))))

    def supply3(f):
        return f(c, K(f(I, K(a))))

    def supply4(f):
        return f(lam([o, o], lambda u, v: f(lam([o, o], lambda *_: v), u)), c(a))

    unary = [
        lambda x, p, s: a, lambda x, p, s: p, lambda x, p, s: x(s(p)),
        lambda x, p, s: s(x(a)), lambda x, p, s: s(s(a)),
        lambda x, p, s: c(s(b)), lambda x, p, s: s(c(p)),
        lambda x, p, s: x(p), lambda x, p, s: s(a)]
    binary = [
        lambda x, p, r, s: r(s(a)), lambda x, p, r, s: s(r(a)),
        lambda x, p, r, s: r(r(s(p))), lambda x, p, r, s: s(x(p)),
        lambda x, p, r, s: r(p), lambda x, p, r, s: x(s(r(a)))]
    mixed = [
        lambda x, p, f, y: f(a, y), lambda x, p, f, y: f(p, y),
        lambda x, p, f, y: x(f(y, a)), lambda x, p, f, y: f(f(a, p), y),
        lambda x, p, f, y: f(y, b), lambda x, p, f, y: y]
    return [(lam([G, G], supply1), product(unary, repeat=2)),
            (lam([G], supply2), product(unary)),
            (lam([H], supply3), product(binary)),
            (lam([D], supply4), product(mixed))]


def test_menus():
    total = yes = checks = 0
    for given, programs in examples():
        cs, tree = columns(given.ty), normal(given)[1]
        assert order(given.ty) == 4
        cases = []
        for w in words:
            xs = [0, 2] + ([1] if 'z' in w else []) + ([3] if 'h' in w else [])
            for old in product(xs, range(2 if 'z' in w else 1)):
                row = (0, w, old)
                out = list(menus(cs, tree, row))
                cases.append((row, out))
        memo = {}

        def test(body, arities, child):
            key = body, arities, child
            if key not in memo:
                _, w, entries = child
                args = [term(r, val) for r, val in zip((1, 0) + arities, entries)]
                memo[key] = normal(body(*args)) == normal(words[w])
            return memo[key]

        for bodies in programs:
            for (t, w, old), choices in cases:
                x, p = slots[old[0]], (b, z)[old[1]]
                ds = [lam([arrow(*([o]*(r+1))) for r in ars],
                          lambda *new: body(x, p, *new))
                      for body, ars in zip(bodies, cs)]
                direct = normal(given(*ds)) == normal(words[w])
                permitted = any(all(test(bodies[i], cs[i], child) for i, child in option)
                                for option in choices)
                assert direct == permitted, (tree, w, old, bodies)
                total += 1
                yes += direct
                checks += len(choices)
    assert 0 < yes < total
    print('menus', total, 'typed calls,', yes, 'positive,', checks, 'options across calls')
    return total


# Direct first-order saturation for mixed lists. This evaluator knows nothing
# about choosing a root, erasing names, adding proxies, or compiling supplies.
# A global pattern is (prefix, index) with index -1 for a constant a.
def direct(rows, patterns):
    goals = tuple(w for t, w, xs in rows)

    def trim(i, word):
        return word if goals[i].endswith(word) else '*'

    data = [tuple(trim(i, 'a') for i in range(len(rows))), ('*',)*len(rows)]
    ops = [[('c', 0)]*len(rows), [patterns[t] for t, _, _ in rows]]
    for j in range(len(rows[0][2])):
        # Here index -2 denotes constant z, -3 the spare.
        ops.append([('', -3) if xs[j] == 0 else ('', -2) if xs[j] == 1
                    else ('h' if xs[j] % 2 else '', xs[j]//2-1) for _, _, xs in rows])
    seen = set(data)
    while True:
        prev = list(seen)
        for op in ops:
            n = 1+max([-1]+[j for _, j in op])
            for args in product(prev, repeat=n):
                value = tuple(trim(i, prefix + (args[j][i] if j >= 0 else 'a' if j == -1
                                               else 'z' if j == -2 else '*'))
                              for i, (prefix, j) in enumerate(op))
                seen.add(value)
        if goals in seen or len(prev) == len(seen):
            return goals in seen


def test_large():
    ar = (1, 1)
    left = [('z', (1, 0)), ('z', (2, 1)), ('z', (1, 2)), ('z', (0, 1)),
            ('hz', (3, 1)), ('hz', (1, 3)), ('a', (2, 2)), ('ha', (3, 2))]
    right = [('ca', (0, 0)), ('ca', (2, 0)), ('ca', (0, 2)), ('cz', (1, 0)),
             ('cz', (2, 1)), ('ha', (2, 3)), ('hz', (1, 3)), ('z', (2, 1))]
    patterns = [(('', 0), ('', 1)), (('', 0), ('c', -1)), (('', 0), ('', 0)),
                (('', 1), ('c', 1)), (('', 0), ('', -1))]

    def supply(prefix, j):
        return lam([o, o], lambda *xs: (c if prefix else I)(a if j == -1 else xs[j]))

    positive = total = 0
    used = set()
    for pair in patterns:
        ps = tuples([(supply(*tag),) for tag in pair])
        for (w, x), (v, y) in combinations(left, 2):
            if 'a' in w and 'a' in v:
                continue
            for name, r in right:
                rows = ((0, w, x), (0, v, y), (1, name, r))
                info = {}
                ans = decide(ps, state(ar, rows), info)
                assert ans == direct(rows, pair), (rows, pair, ans)
                used.update(info['rules'])
                positive += ans
                total += 1
    assert 0 < positive < total and {'split', 'proxy', 'local'} <= used
    print('mixed cuts', total, 'compared,', positive, 'positive, rules', sorted(used))
    return total


def test_pair():
    # A = ((o→o)→o)→o. Each yes has a direct typed witness here.
    fs = [lam([G], lambda d: d(I)), lam([G], lambda d: d(K(d(I)))),
          lam([G], lambda d: d(lam([o], lambda x: d(K(x))))),
          lam([G], lambda d: d(c)), lam([G], lambda d: c(d(I)))]
    y = arrow(G, o)
    assert order(arrow(y, o)) == 5 and all(f.ty == y for f in fs)
    direct = lam([y], lambda f: f(lam([S], lambda s: s(a))))
    const = lam([y], lambda f: f(lam([S], lambda s: a)))
    yes = 0
    maxrows = 0
    for i, j in product(range(len(fs)), repeat=2):
        info = {}
        f, g = fs[i], fs[j]
        ans = decide(tuples(((f,), (g,))), START, info)
        maxrows = max(maxrows, info['max_rows'])
        want = i < 3 and j == 3 or i < 4 and j == 4
        assert ans == want, (i, j)
        if ans:
            w = const if j == 4 else direct
            assert normal(w(f)) == normal(a) and normal(w(g)) == normal(c(a))
            yes += 1

    # Both supplies now use a callback delivering a previous ground variable.
    # f uses it plainly. g wraps the delivered variable in c.
    f = fs[2]
    g = lam([G], lambda d: d(lam([o], lambda x: d(K(c(x))))))
    twice = lam([y], lambda t: t(lam([S], lambda s: s(s(a)))))
    nested = lam([y], lambda t: t(lam([S], lambda s: s(t(lam([S], lambda _: a))))))
    assert decide(tuples(((f,), (g,))), START)
    for w in (direct, nested):
        assert normal(w(f)) == normal(a) and normal(w(g)) == normal(c(a))
    assert normal(twice(f)) == normal(a) and normal(twice(g)) == normal(c(c(a)))
    print('closed pairs', 26, 'compared,', yes + 1, 'positive, up to', maxrows, 'rows')
    return 26


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    calls, cuts, pairs = test_menus(), test_large(), test_pair()
    print('PASS:', calls, 'typed menu checks,', cuts, 'mixed cuts,', pairs, 'closed pairs')
