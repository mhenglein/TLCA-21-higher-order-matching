"""Local checks for twoslots.md. Standard library, Python 3.9+."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from ray import node, value
from replay import J, K, S, arrow, lam, normal, o, order
from rows import P, left, read, right
from support import check_row

# 0 = miss, 1 = hit. Directions are numbered from 2.
D, H = 0, 1
C = arrow(P, P, o)
Y = arrow(C, o)


def trees(first, a, b):
    arms = [D, H] + [node(1-first, *z) for z in product((D, H), repeat=b)]
    return [node(first, *v) for v in product(arms, repeat=a)]


def profiles(a, b):
    for n in range(a+1):
        for w in permutations(range(2, a+2), n):
            for end in (D, H):
                yield w, end
            for i, j in product(w, range(2, b+2)):
                yield w, (i, j)


def evaluate(c, profile):
    w, end = profile
    for i in w:
        if c[1][i-2] in (D, H):
            return c[1][i-2]
    if end in (D, H):
        return end
    i, j = end
    return c[1][i-2][1][j-2]


@lru_cache(None)
def positive(t):
    """Minimal inside positives."""
    if t == D:
        return ()
    if t == H:
        return ((D, D),)
    first, branches = t
    out = [(H, D)]
    for i, branch in enumerate(branches, 2):
        if branch == H:
            out.append((i, D))
        elif branch != D:
            out.append((i, H))
            out.extend((i, j) for j, v in enumerate(branch[1], 2) if v)
    return tuple(pair[::-1] if first else pair for pair in out)


def entries(j, alpha, beta, answer, backup, guard=True):
    F, R = alpha
    f, r = beta
    if f in (D, H):
        x = f
    elif f != j:
        x = backup
    elif F in (D, H) or F == j:
        x = F
    else:
        x = R if R in (D, H) else answer
    if guard and r in (D, H):
        z = r
    elif R in (D, H):
        z = R
    else:
        z = r if r in (D, H) or R == r else answer
    return x, z


def lowering(c, j, d, alpha, beta, stats):
    x, z = entries(j, alpha, beta, H, value(c, beta))
    if z >= 2 and z != d:
        z = D
    assert x in (D, H, j)
    assert value(c, (x, z)), (c, j, d, alpha, beta, x, z)
    stats['tests'] += 1
    if not value(c, beta):
        stats['artificial fresh'] += 1
    if not value(c, alpha):
        stats['artificial saved'] += 1
    if not value(c, entries(j, alpha, beta, H, value(c, beta), False)):
        stats['fresh guard used'] += 1


def verify(s, t, first, profile, j, stats):
    target = trees(first, t, s) if first else trees(first, s, t)
    winners = [c for c in target if evaluate(c, profile)]
    if not winners:
        return
    losers = [c for c in target if not evaluate(c, profile)]
    w, end = profile
    stats['profiles'] += 1
    seen = set()

    def sufficient(pairs):
        # All lists have a test H at the first slot, D at the other.
        # This rules out bottom and every tree with the other root.
        if pairs in seen:
            return
        seen.add(pairs)
        assert ((D, H) if first else (H, D)) in pairs
        assert not any(all(value(l, v) for v in pairs) for l in losers), (profile, pairs)
        stats['sufficient'] += 1

    def verify_pair(old, c, fresh, d):
        sufficient(old)
        for alpha in old:
            rows = fresh(alpha)
            sufficient(rows)
            for beta in rows:
                lowering(c, j, d, alpha, beta, stats)

    if not first:
        def prefix(i):
            return ((H, D),) + tuple((k, H) for k in w[:w.index(i)]) + ((i, D),)
        if end == D:
            old = prefix(j if j in w else w[-1])
            for c in winners:
                i = next(k for k in w if c[1][k-2] == H)
                rows = prefix(i)
                verify_pair(old, c, lambda _: rows, D)
        else:
            old = ((H, D),) + tuple((k, H) for k in range(2, s+2))
            if end != H:
                old += (end,)
            for c in winners:
                verify_pair(old, c, lambda _: positive(c), D if end == H else end[1])
        return

    if not w:
        assert end == H
        for c in winners:
            verify_pair(((D, H),), c, lambda _: ((D, H),), D)
        return
    d = w[0]
    sample = next((a for a in winners if a[1][d-2] not in (D, H)), winners[0])
    for c in winners:
        verify_pair(positive(sample), c, lambda a: positive(c) if a[1] == d
                    else ((D, H), (D, d)), d)


def algebra():
    for s, t in [(2, 2), (3, 2), (2, 3)]:
        stats = Counter()
        ns = []
        for first in [0, 1]:
            ps = list(profiles(t, s) if first else profiles(s, t))
            ns.append(len(ps))
            for p in ps:
                # A permutation of f positions takes any preferred arm to this one.
                verify(s, t, first, p, s+1, stats)
        assert stats['artificial fresh'] and stats['artificial saved'] and stats['fresh guard used']
        print("slot arities", s, t, "word counts", *ns, dict(stats))


def direction(n, i, b, p):
    return lam([o]*n, lambda *x: (b, p, *x)[i])


def body(F, R, f, r, a, w, cont, guard=True):
    """The recursive continuation gets F,R and four fresh unary parameters."""
    def use(v, u, l, j):
        def inner(x, z):
            v0 = R(l(x), j(z))
            return u(v0) if guard else v0
        return cont(lam([o, o], lambda x, z: v(z)), lam([o, o], inner))
    return lam([S]*4, use)(
        lam([o], lambda z: f(w, F(R(a, a), z))),
        lam([o], lambda z: r(z, z)),
        lam([o], lambda z: r(z, a)),
        lam([o], lambda z: r(a, z)))


def truth_table():
    count = 0
    for F, R, f, r, a, w in product(range(4), range(4), range(4), range(4),
                                    range(2), range(2)):
        x, z = entries(3, (F, R), (f, r), a, w)
        for q, i, j in product(range(2), repeat=3):
            def trial(b, g, p):
                v = (b, p)
                return body(*(direction(2, k, b, p) for k in (F, R, f, r)), v[a], v[w],
                            lambda t, h: (t, h)[q](v[i], v[j]))
            check_row(read(trial, 1), bool((D, H, i, j)[(x, z)[q]]))
            count += 1
    print("typed slot table", count)


def source():
    E = arrow(P, P, P, P, o)

    def old(y, e):
        return y(lam([P, P], lambda f, r: y(lam([P, P], lambda k, l: e(f, r, k, l)))))

    def new(y, e, guard):
        def save(F, R):
            def call(c, cont):
                def fresh(f, r):
                    # Witnesses to existence of the two inside auxiliaries.
                    a = y(lam([P, P], c))
                    w = c(f, r)
                    return body(F, R, f, r, a, w, cont, guard)
                return y(lam([P, P], fresh))

            def again(x, z):
                return call(lambda k, l: e(x, z, k, l), lambda k, l: e(x, z, k, l))
            return call(lambda x, z: y(lam([P, P], lambda k, l: e(x, z, k, l))), again)
        return y(lam([P, P], save))

    terms = (lam([Y, E], old), lam([Y, E], lambda y, e: new(y, e, True)),
             lam([Y, E], lambda y, e: new(y, e, False)))
    assert [order(t) for t in (C, Y, E, J.ty)] == [3, 4, 3, 4]
    assert all(order(t.ty) == 5 for t in terms)

    def before(mode, i, under, j, b, g, p):
        k = (left, right)[i]

        def supply(c):
            if mode == 0:
                return c(left, K(K(c(right, k))))
            if mode == 1:
                return c(right, lam([o, o], lambda u, v: c(left, K(K((u, v)[i])))))
            return c(right, k)

        def finish(f, r, h, s):
            def late(x):
                def get(w, a):
                    return w(a, b) if not i else w(b, a)
                result = get(r, get(s, x))
                return f(b, h(b, result)) if under else result
            z = g(lam([o], late))
            return z if under else f(r(b, b), h(s(b, b), z))
        return terms[j](lam([C], supply), lam([P]*4, finish))

    def inside(mode, j, b, g, p):
        def supply(c):
            if mode < 2:
                return c(right, K(K(c(left, K(K(b))))))
            if mode == 2:
                return c(right, lam([o, o], lambda u, v: c(left, K(K(v)))))
            if mode == 3:
                return c(K(K(b)), right)
            return c(left, K(K(c(right, left))))

        def finish(f, r, k, l):
            if mode == 0:
                return f(p, r(b, b))
            if mode == 1:
                return f(b, k(p, l(b, b)))
            if mode == 2:
                return f(r(b, b), r(b, k(l(b, b), l(b, p))))
            if mode == 3:
                return r(b, l(b, p))
            return f(r(b, b), r(k(l(b, b), l(p, b)), b))
        return terms[j](lam([C], supply), lam([P]*4, finish))

    count = 0
    for mode, i, under in product(range(3), range(2), (False, True)):
        if under and mode != 2:
            continue
        tests = [read(lambda *args: before(mode, i, under, j, *args), 0) for j in [0, 1]]
        assert normal(tests[0]) == normal(tests[1])
        for test in tests:
            check_row(test, True)
            count += 1
    print("typed before", count)
    for mode in range(5):
        for j in (0, 1, 2):
            t = read(lambda *args: inside(mode, j, *args), 1)
            check_row(t, j != 2 or mode not in (0, 1))
    print("typed inside including guard controls", 15)


if __name__ == "__main__":
    algebra()
    truth_table()
    source()
