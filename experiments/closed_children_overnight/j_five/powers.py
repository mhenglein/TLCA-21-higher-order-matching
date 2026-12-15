"""Controls for powers.md. Positive searches must print a matching typed term."""
from collections import Counter
from itertools import product
from _powers import (a, b, c, columns, first, hit, kinds, menus, miss,
                     power, row, solve)
from literal import examples
from replay import G, I, K, S, Term, arrow, lam, normal, o, order


z = Term(o, 'z')
pro = (0, 0)


def supply(r, pair):
    j, h = pair
    if j < 0:
        return lam([o]*r, lambda *vs: z if j == -1 else b)
    assert j < r
    return lam([o]*r, lambda *vs: Term(S, h)(vs[j]) if h else vs[j])


def deficit(term, want):
    # Count from actual normal forms. Never assume equality of word orders.
    t, w, leaf, xs = want
    name, arg = normal(term)[1]
    letters = Counter(w)
    while arg:
        assert len(arg) == 1
        letters[0 if name == 'c' else name] -= 1
        name, arg = arg[0]
    d = letters.pop(0, 0)
    if name != leaf or any(letters.values()) or d < 0 or (d and not t):
        return -1
    return d


def menu_checks():
    def more(f):
        return f(lam([o], lambda x: c(c(x))), c)

    def calls(f):
        return f(lam([o], lambda x: f(K(c(x)))))

    binary = [lambda x, p, s, u: s(s(u(p))),
              lambda x, p, s, u: u(s(x(p))),
              lambda x, p, s, u: x(x(s(u(a))))]
    twice = [lambda x, p, s: s(s(p)), lambda x, p, s: x(s(s(a))),
             lambda x, p, s: s(x(s(c(p))))]
    data = examples() + [(lam([arrow(S, S, o)], more), product(binary)),
                         (lam([G], calls), product(twice))]
    words = [(), (0,), (1,), (1, 1), (0, 1), (0, 0), (0, 0, 0), (0, 1, 1),
             (0, 0, 1), (0,)*4, (0,)*5]
    count = yes = repeated = 0
    for y, programs in data:
        cs = columns(y.ty)
        t = normal(y)[1]
        assert order(y.ty) == 4
        cases = {}
        for w, leaf, i, j in product(words, 'az', (pro, miss, hit, (0, 1)), (miss, hit)):
            want = row(1, w, leaf, (i, j))
            if want not in cases:
                cases[want] = list(menus(cs, t, want))

        memo = {}

        def test(body, ar, child):
            key = body, ar, child
            if key not in memo:
                vs = [supply(r, slot) for r, slot in zip((1, 0)+ar, child[3])]
                memo[key] = deficit(body(*vs), child)
            return memo[key]

        for bodies in programs:
            for want, options in cases.items():
                x, p = [supply(r, slot) for r, slot in zip((1, 0), want[3])]
                ds = [lam([arrow(*([o]*(r+1))) for r in ars],
                          lambda *args: body(x, p, *args)) for ars, body in zip(cs, bodies)]
                d = deficit(y(*ds), want)
                exact = any(all(test(bodies[i], cs[i], child) == 0 for i, child in opt)
                            for opt in options)
                assert exact == (d == 0)
                if exact:
                    yes += 1
                    repeated += int(any(
                        all(test(bodies[i], cs[i], ch) == 0 for i, ch in opt)
                        and any(any(h and ch[1].count(h) > 1 for h in ch[1])
                                for i, ch in opt) for opt in options))
                # If all subcalls can defer multiples of 2, so can the whole call.
                relaxed = any(all(test(bodies[i], cs[i], ch) in (0, 2, 4) for i, ch in opt)
                              for opt in options)
                assert not relaxed or d in (0, 2, 4)
                count += 1
    # Use two different fresh marks on two old arguments and compare an
    # interchange of the two private letters by counting their occurrences.
    y = lam([G], lambda f: f(c))
    tags = {(0, 1), (0, 2)}
    for old in ((i, j) for i, j in product(sorted(tags), repeat=2) if i != j):
        w = row(1, (0, 1, 2), 'a', old)
        f = lambda x, y, s: y(s(x(a)))
        x, h = (supply(1, val) for val in old)
        assert deficit(y(lam([S], lambda s: f(x, h, s))), w) == 0
        assert any(all(deficit(f(*(supply(1, v) for v in ch[3])), ch) == 0 for i, ch in opt)
                   for opt in menus(((1,),), normal(y)[1], w))
        count += 1
        yes += 1
    assert repeated
    print('menus', count, 'typed calls', yes, 'exact', repeated, 'with a repeated private mark')
    return count


def open_tests():
    # y takes an unused third-order argument and three old locals.
    # It realizes the two selected trees directly. Enumerate probes by
    # concrete assignments of projections and constant ground holes.
    p = arrow(o, o, o)
    ar, ts = (2, 1, 1), [p, S, S]
    unused = lam([S], lambda _: a)
    one, two = Term(o, 's'), Term(o, 't')
    endpoints = {'s': 0, 't': 1, 'a': -3}
    trees = [
        lambda f, x, y: f(x(a), y(a)),
        lambda f, x, y: x(f(y(a), f(a, x(a)))),
        lambda f, x, y: y(x(y(f(a, a)))),
        lambda f, x, y: a,
        lambda f, x, y: c(f(x(f(y(a), a)), c(y(y(a))))),
        lambda f, x, y: c(x(x(c(f(a, y(a)))))),
        lambda f, x, y: c(f(f(c(x(a)), a), c(f(a, x(a))))),
        lambda f, x, y: c(y(f(y(x(a)), a))),
        lambda f, x, y: c(c(a))]

    def read(expr):
        h, args = normal(expr)[1]
        w = []
        while args:
            w.append(0 if h == 'c' else h)
            h, args = args[0]
        return tuple(sorted(w)), h

    def constant(r, val):
        return lam([o]*r, lambda *args: val)

    all_probes = set()
    count = debts = wrapped = 0
    for u, v in product(trees[:4], trees[4:]):
        fs = [lam([G]+ts, lambda d, *vs: tree(*vs)) for tree in (u, v)]
        assert order(fs[0].ty) == 4
        ps = {}
        options = [[(j, 0) for j in range(r)] + [(q, 0) for q in (-1, -2)] for r in ar]
        for sel in product(*options):
            def app(y, inputs, sel=sel):
                return y(unused, *(constant(r, inputs[-j-1]) if j < 0 else supply(r, (j, 0))
                                   for r, (j, _) in zip(ar, sel)))
            vals = [read(app(y, (one, two))) for y in fs]
            end = tuple(endpoints[x] for _, x in vals)
            if end not in kinds:
                continue
            m = len(vals[1][0])
            code = lambda env, xs, args, app=app: app(env[0], tuple(args)+(b, b))
            ps[m, end] = ('probe', m, 1+max((-1,)+end), end, code)
            all_probes.add(end)

        D = {0}
        for m, end in ps:
            if end == kinds[0]:
                D |= {d+k*m for d in D for k in range(1, 7) if d+k*m <= 6}
        pools = [[], []]
        for t, fn in enumerate(fs):
            opts = [[miss, hit]+[(j, h) for j in range(r) for h in range(t+1)] for r in ar]
            for xs in product(*opts):
                w, leaf = read(fn(unused, *(supply(r, x) for r, x in zip(ar, xs))))
                if leaf != 'b' and len(w) <= 6:
                    pools[t].append(row(t, w, leaf, xs))
        us = sorted(set(pools[0]))
        vs = sorted(set(pools[1]))
        for j in range(19):
            def pick(seq, k):
                return seq[k % len(seq)]

            rows = sorted({pick(us, j), pick(us, 3*j+1), pick(vs, 2*j), pick(vs, 7*j+2)})
            if (len(rows) < 3 or sum(w.count(0) for _, w, _, _ in rows) > 6
                    or any(sum(leaf == 'a' for col, _, leaf, _ in rows if col == t) > 1
                           for t in range(2))):
                continue
            printer = first(ar, tuple(rows), ps.values(), D)
            assert printer is not None
            for req in rows:
                t, w, leaf, xs = req
                vs1 = tuple(supply(r, x) for r, x in zip(ar, xs))
                d = deficit(printer((fs[t],), vs1), req)
                assert d in D
                debts += int(d > 0)
                wrapped += int(w.count(1) > 1)
            count += 1
    assert count and debts and wrapped and all_probes == set(kinds)
    print('open', count, 'cuts', debts, 'nonzero deficits', wrapped, 'rows with repeated marks')
    return count


def example():
    f = lam([G], lambda d: d(I))
    g = lam([G], lambda d: d(K(d(I))))
    u = lam([S], lambda w: w(a))
    v = lam([S], lambda w: c(c(w(c(a)))))
    z5 = lam([f.ty, u.ty], lambda y, t: y(lam([S], lambda x: t(lam([o], lambda j: x(j))))))
    assert order(z5.ty) == 5
    assert normal(z5(f, u)) == normal(a) and normal(z5(g, v)) == normal(power(5, a))
    cut = (row(0, (), 'a', (pro,)), row(1, (0,)*2, 'z', (hit,)),
           row(1, (0,)*3, 'a', (pro,)))
    assert ((0, cut[0]),) in menus(((1,),), normal(f)[1], row(0, (), 'a', ()))
    assert ((0, cut[1]), (0, cut[2])) in menus(((1,),), normal(g)[1], row(1, (0,)*5, 'a', ()))
    # Even with every increment and nullary operation not excluded by
    # section 7, no exact first-order tree exists. Only use real code below
    # for the relaxed tree (the single nullary operation t I).
    extra = [('probe', k, 1, kinds[0], None) for k in (0, 2, 4)]
    extra += [('probe', k, 0, kinds[-1], None) for k in (0, 2, 3, 4, 5)]
    assert first((1,), cut, extra, {0}) is None
    really = ('probe', 3, 0, kinds[-1], lambda env, xs, args: env[1](I))
    body = first((1,), cut, [really], {0, 2, 4})
    assert body is not None
    for req, d in zip(cut, [0, 2, 0]):
        t, _, _, xs = req
        assert deficit(body(((f, u), (g, v))[t], (supply(1, xs[0]),)), req) == d
    corrected = lam([f.ty, u.ty], lambda y, t:
                    t(lam([o], lambda _: y(lam([S], lambda x: body((y, t), (x,)))))))
    assert normal(corrected(f, u)) == normal(a)
    assert normal(corrected(g, v)) == normal(power(5, a))
    return (f, u), (g, v)


def closed():
    tests = wins = largest = 0

    def check(fs, gs, n, expected):
        nonlocal tests, wins, largest
        info = {}
        answer = solve(fs, gs, n, info)
        assert (answer is not None) == expected
        if expected:
            assert order(answer.ty) == 5
            assert normal(answer(*fs)) == normal(a)
            assert normal(answer(*gs)) == normal(power(n, a))
            wins += 1
        largest = max(largest, info['max_rows'])
        tests += 1
        return info

    fs, gs = example()
    for n in range(6):
        info = check(fs, gs, n, n != 1)
        assert info['increments'] == list(range(0, n+1, 2))
    print('n=5', info)
    const2 = lam([G], lambda d: c(c(d(I))))
    for n in range(7):
        check((fs[0],), (const2,), n, n % 2 == 0)
    restart = lam([G], lambda d: d(lam([o], lambda x: d(K(x)))))
    charged = lam([G], lambda d: d(lam([o], lambda x: d(K(c(x))))))
    ref = [fs[0], gs[0], restart, lam([G], lambda d: d(c)), lam([G], lambda d: c(d(I)))]
    for i, j in product(range(5), repeat=2):
        check((ref[i],), (ref[j],), 1, i < 3 and j == 3 or i < 4 and j == 4)
    for n in (2, 3, 4):
        check((restart,), (charged,), n, True)
        check((restart,), (fs[0],), n, False)
        check((gs[0],), (restart,), n, False)
    assert largest == 4
    print('closed', tests, 'answers', wins, 'with typed witnesses, up to', largest, 'rows')
    return tests


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    print('PASS:', menu_checks(), 'menu checks,', open_tests(), 'cuts,', closed(), 'closed tests')
