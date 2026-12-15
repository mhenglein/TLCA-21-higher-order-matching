"""Small checks of guards.md. Python 3.9+, no packages."""
from collections import Counter, defaultdict
from itertools import combinations, product
from paths import AR, END, HIT, L, MISS, OLD, PIN, R, SITES, TREE, ev
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, check_row, left, read, right


def omega(qs):
    def clash(i, j):
        return any(x >= L and y >= L and x != y
                   for x, y in zip(qs[i][1], qs[j][1]))
    return max(k for k in range(len(qs)+1)
               if any(all(clash(i, j) for i, j in combinations(a, 2))
                      for a in combinations(range(len(qs)), k)))


def ancestors(qs, trials, stats):
    # Keep separate occurrences. This family uses the inside path test,
    # so support can ignore global heads in computing the older choices.
    allowed, prefix, support = {}, {}, {}

    def build(tree, before, path):
        if isinstance(tree, str):
            return tree
        i, *kids = tree
        if i == 'f':
            return ('f', *(build(c, before, path) for c in kids))
        v = {q: qs[q][1][SITES[i]] for q in before
             if qs[q][1][SITES[i]] >= L}
        if not v:
            return PIN
        support[i], allowed[i], prefix[i] = set(v), set(v.values()), path
        return (i, *(build(c, {q for q in v if v[q] == j}, path+((i, j),))
                     if j in allowed[i] else PIN for j, c in enumerate(kids, L)))
    body = build(TREE, range(len(qs)), ())

    def record(t, old):
        a, path = body, ()
        while not isinstance(a, str):
            i, *kids = a
            if i == 'f':
                if t == HIT:
                    return path+((END, HIT),)
                a = kids[t-L]
                continue
            assert prefix[i] == path
            d = old[SITES[i]]
            assert d != MISS
            if d not in allowed[i]:
                stats['unsupported'] += d != HIT
                return path+((i, HIT),)
            path += ((i, d),)
            a = kids[d-L]
        return path+((a, HIT),)

    def extends(a, b):
        if a == b:
            return True
        # Can prolong only a hit at the same site.
        n = len(a)-1
        return n+1 < len(b) and a[:n] == b[:n] and a[n][0] == b[n][0]

    def implementation(i, old, h):
        for a, j in prefix[i]:
            c = old[SITES[a]]
            if c != j:
                return c if c < L else h
        c = old[SITES[i]]
        return c if c < L or c in allowed[i] else h

    def actual(old, h):
        return [implementation(i, old, h) if i in prefix else MISS for i in SITES]

    for q, (t, old) in enumerate(qs):
        vals = actual(old, MISS)
        req = [old[SITES[i]] if q in support.get(i, ()) else MISS for i in SITES]
        assert all(b == MISS or a == b for a, b in zip(vals, req))
        assert ev(body, t, vals) == ev(body, t, req) == HIT
    width = omega(qs)
    if width < len(qs):
        stats['narrower'] += 1
    for t, rows in trials.items():
        recs = {xs: record(t, xs) for xs in rows}
        paths = set(recs.values())
        longest = [a for a in paths if not any(a != b and extends(a, b)
                                               for b in paths)]
        assert len(longest) <= width
        stats['maximal'] += len(longest)
        tests = {}
        for a in longest:
            req, h = [MISS]*len(SITES), MISS
            for i, d in a:
                if i == PIN:
                    h = HIT
                elif i != END:
                    req[i] = d
            assert ev(body, t, req, h) == HIT
            tests[a] = req
        for old, path in recs.items():
            vals = actual(old, HIT)
            assert ev(body, t, vals, HIT) == HIT
            for a in longest:
                if not extends(path, a):
                    continue
                assert all(v == HIT or d in (MISS, v)
                           for v, d in zip(vals, tests[a]))
                stats['proper extensions'] += path != a
                stats['associations'] += 1
            stats['covered'] += 1
            assert any(extends(path, a) for a in longest)


def enumerate_guards():
    old = list(product(*(range(r+2) for r in AR)))
    rows, qs, stats = defaultdict(list), [], Counter()
    for t, xs in product((HIT, L, R), old):
        if ev(OLD, t, xs) != HIT:
            continue
        rows[t].append(xs)
        if HIT not in xs:
            qs.append((t, xs))
    for pair in product(qs, repeat=2):
        ancestors(pair, rows, stats)
    triple = [(L, (L, L, L, MISS, L)), (R, (L, R, L, MISS, MISS)),
              (L, (R, L, L, MISS, L))]
    assert all(a in qs for a in triple)
    ancestors(triple, rows, stats)
    assert min(stats[k] for k in ('narrower', 'proper extensions', 'unsupported')) > 0
    print(len(qs)**2, 'pairs and one triple', dict(stats))


C = arrow(P, S, S, o)
Y = arrow(C, o)
Q0 = -1
# a, j, u, r, d. Independent variables for the two surviving uses of u.
BASE = [S, P, S, S, o]


def original(y, a, j, u, r, d):
    return y(lam([P, S, S], lambda f, v, w:
                 f(a(j(u(v(w(d))), v(u(w(d))))), r(v(d)))))


def pruned(y, a, j, u0, u1, h):
    return y(lam([P, S, S], lambda f, v, w:
                 f(a(j(u0(v(w(h))), v(u1(w(h))))), h)))


def expanded(y, a, j, u, r, d):
    h = original(y, a, j, u, r, d)
    j0 = lam([o, o], lambda l, k: a(j(l, k)))
    u0 = lam([o], lambda z: a(j(u(z), h)))
    u1 = lam([o], lambda z: a(j(h, u(z))))
    return pruned(y, a, j0, u0, u1, h)


def supply(t, b, g):
    def y(c):
        if t == Q0:
            return g(lam([o], lambda x: c(left, I, K(x))))
        if t == 3:
            return c(left, I, K(b))
        first, second = (right, left) if t == 2 else (left, right)
        return c(first, lam([o], lambda z: c(second, K(z), I)), K(b) if t == 0 else I)
    return lam([C], y)


def trial(mode, t, xs):
    def body(b, g, p):
        y = supply(t, b, g)
        vs = [[K(b), K(p), I][x] for x in (xs[0], xs[2], xs[3])]
        sel = [K(K(b)), K(K(p)), left, right][xs[1]]
        args = (vs[0], sel, vs[1], vs[2], (b, p)[xs[4]])
        return mode(y, *args)
    return read(body, int(t != Q0))


def typed():
    assert order(Y) == 4 and order(J.ty) == 4
    for m in (original, pruned, expanded):
        assert order(lam([Y]+BASE, m).ty) == 5
    checked, packed, roots = 0, 0, []
    for j in (L, R):
        for m in (original, expanded, pruned):
            xs = (L, j, L, MISS, MISS) if m != pruned else (
                L, j, L if j == L else MISS, L if j == R else MISS, MISS)
            row = trial(m, Q0, xs)
            check_row(row, True)
            roots.append(row)
            checked += 1
    # Independent ground calculation with unary inputs I, K b or K p.
    def action(i, val):
        return val if i == L else i

    def sel(i, x, y):
        return i if i < L else x if i == L else y

    def ans(t, xs):
        a, j, u, r, d = xs
        if t == 2:
            return action(r, action(a, sel(j, action(u, d), d)))
        z = d if t == 1 else MISS
        if t == 3:
            return action(a, action(u, z)) if j >= L else action(a, j)
        return action(a, sel(j, action(u, action(r, z)), action(r, action(u, z))))
    # When t=2, outer f=R has v z=c L (K z) I.
    # The original right branch is r(v d), hence outer continuation d.
    # Both left slots in inner c use the constant function K d.
    for t in range(4):
        good = []
        for xs in product(range(3), range(4), range(3), range(3), range(2)):
            ok = ans(t, xs) == HIT
            if ok:
                good.append(xs)
            check_row(trial(original, t, xs), ok)
            checked += 1
        print('t', t, 'positive original rows', len(good))
        for xs in good:
            row = trial(expanded, t, xs)
            check_row(row, True)
            checked += 1
            if xs == good[0]:
                assert normal(pack([roots[0], roots[3], row])) == normal(J)
                packed += 1
        # Pruned rows compress to the two end records, or just h.
        if t == 2:
            tests = [(MISS,)*4+(HIT,)]
        else:
            k = HIT if t == 3 else L
            h = MISS if t == 3 else HIT
            tests = [(L, L, k, MISS, h), (L, R, MISS, k if t == 3 else MISS, h)]
        for a, j, u, r, d in good:
            v = (a, action(a, j), action(a, sel(j, u, HIT)),
                 action(a, sel(j, HIT, u)), HIT)
            assert any(all(w == HIT or f in (MISS, w) for w, f in zip(v, test))
                       for test in tests)
        for xs in tests:
            r = trial(pruned, t, xs)
            check_row(r, True)
            checked += 1
            u = xs.index(HIT)
            bad = tuple(MISS if i == u else v for i, v in enumerate(xs))
            check_row(trial(pruned, t, bad), False)
            checked += 1
            assert normal(pack([roots[2], r])) == normal(J)
            packed += 1
    # Detect two incomparable tags on the inner call. Distinguish t=0,1,2.
    for t in (0, 1, 2):
        def probe(b, f, h):
            def arg(p, v, w):
                return p(f(v(b)), h(v(b)))
            return supply(t, b, None)(lam([P, S, S], arg))
        expected = lam([o, S, S], lambda b, f, h: h(f(b)) if t == 2 else f(h(b)))
        assert normal(lam([o, S, S], probe)) == normal(expected)
    flags = {}
    for t in range(4):
        def bits(i):
            def body(b, g, p):
                return supply(t, b, g)(lam([P, S, S], lambda f, v, w:
                       [w(p), f(p, b), f(v(b), p)][i]))
            u = read(body, 1)
            val = normal(u) == normal(read(lambda b, g, p: p, 1))
            check_row(u, val)
            return int(val)
        flags[t] = tuple(bits(i) for i in range(3))
    assert len(set(flags.values())) == 4
    print('typed', checked, 'products', packed, '3 open tag trials, 12 supply bits', flags)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    enumerate_guards()
    typed()
