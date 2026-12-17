"""Controls for prefix_cost.md. Local scripts, standard library, Python 3.9+."""
from collections import Counter
from itertools import permutations, product

from domains import thin
from ray import branch, value
from replay import I, K, S, arrow, lam, normal, o, order
from rows import P, left, read, right
from siblings import D, H, L, R
from support import check_row
from vectors import SETS, combine

BIND = [P, S, S]
C = arrow(*BIND, o)
TYPES = [arrow(arrow(P, o), o), arrow(C, P, o), C, o]


def data(i, b, g, p):
    miss, z = K(K(b)), K(b)

    def w(c):
        return c([left, right, left, right, left, left][i])

    def y(c, d):
        return (c(left, I, z), c(right, z, I),
                c(miss, K(d(c(left, I, z), b)), z),
                c(miss, z, K(d(b, c(right, z, I)))),
                c(left, z, z), d(c(left, z, z), b))[i]

    def e(f, u, v):
        return (g(lam([o], lambda a: f(u(a), b))),
                g(lam([o], lambda a: f(b, v(a)))),
                u(f(p, b)), v(f(b, p)), f(p, b), f(p, b))[i]
    return lam([arrow(P, o)], w), lam([C, P], y), lam(BIND, e), b


def gate(y, E, z):
    return y(lam(BIND, lambda *args: z), K(K(E)))


def full(mode):
    def body(w, y, e, b):
        q = lam([o, o], lambda l, r: w(lam([P], lambda x: x(l, r))))
        E = e(q, I, I)

        def inside(x):
            if mode == "raw":
                return y(e, x)

            def joint(F, U, V):
                def more(kept):
                    if len(kept) < len(SETS):
                        group = SETS[len(kept)]
                        # A deliberately wrong sibling for one marked group.
                        d = q if group.isdisjoint({0, 1}) else x
                        if mode == "broken" and group == {0}:
                            d = K(K(b))
                        return y(lam(BIND, lambda f, u, v:
                                     more(kept+[(group, f, u, v)])), d)

                    def fresh(f, u, v):
                        def unary(i, fresh0, saved):
                            def insert(a):
                                z = saved(a)
                                for block in reversed(kept):
                                    if i in block[0]:
                                        z = block[2+i](z)
                                return fresh0(z)
                            return lam([o], insert)
                        return e(combine(F, f, E), unary(0, u, U), unary(1, v, V))
                    return y(lam(BIND, fresh), x)
                return more([])
            return gate(y, E, y(lam(BIND, joint), x))
        return w(lam([P], inside))
    return lam(TYPES, body)


def typed():
    assert list(map(order, TYPES)) == [4, 4, 3, 1]
    for mode in ("raw", "nested", "broken"):
        sol = full(mode)
        assert order(sol.ty) == 5
        for i in range(6):
            check_row(read(lambda *args: sol(*data(i, *args)), int(i >= 2)),
                      mode != "broken" or i != 2)
    for i in range(6):
        # Independent hole z for the preliminary term. At Q it gives p.
        def test(b, p, z):
            w, y, e, b = data(i, b, lam([S], lambda u: b), p)
            q = lam([o, o], lambda l, r: w(lam([P], lambda x: x(l, r))))
            return gate(y, e(q, I, I), z)
        assert normal(lam([o]*3, test)) == normal(lam([o]*3, lambda b, p, z:
                                                        p if i == 5 else z))
    def bottom(b, g, p):
        _, y, _, _ = data(5, b, g, p)
        return y(lam(BIND, lambda *xs: p), K(K(b)))
    check_row(read(bottom, 1), False)
    print("18 conversions, 6 open preliminary calls and 1 bottom failure")


def paths(sizes):
    for n in range(len(sizes)+1):
        for order_ in permutations(range(len(sizes)), n):
            for vals in product(*(range(L, L+sizes[k]) for k in order_)):
                yield tuple(zip(order_, vals))


def bapply(f, l, r):
    return l if f == L else r if f == R else f


def probes():
    # Inside U,V,Z,Q. Compute all path names, including the rows
    # at Q where a different sibling could transmit the branch.
    sizes = (2, 1, 1)
    stats = Counter()

    def y(i, d, path, z):
        tree = branch(path, z, sizes, D)
        c = lambda f, u, v: value(tree, (f, u, v))
        x, h = c(L, L, D), c(R, D, L)
        return (c(D, bapply(d, x, D), D), c(D, D, bapply(d, D, h)),
                c(L, D, D), bapply(d, c(L, D, D), D))[i]

    all_paths = tuple(paths(sizes))
    named = [[p for p in all_paths if any(y(i, d, p, H) > y(i, d, p, D)
                                            for d in range(4))] for i in range(4)]
    assert list(map(len, named)) == [3, 3, 2, 2]
    for choices in product(*(v+[None] for v in named)):
        candidates = set(k for k, p in enumerate(choices)
                         if p is not None and 0 in dict(p))
        for q in range(1, 16):
            group = {i for i in range(4) if 1 << i & q}
            if not group <= candidates:
                continue
            stats["groups"] += 1
            guard = {1+i for i in group if i < 2}
            for i, p in enumerate(choices):
                if p is None:
                    continue
                if i not in group:
                    assert not (guard & dict(p).keys())
                    continue
                assert p[-1][0] == 0
                for k in range(len(p)+1):
                    for d in range(4):
                        if y(i, d, p, H) > y(i, d, p, D):
                            assert y(i, d, p[:k], H) > y(i, d, p[:k], D)
                    for alpha in thin(p[:k], 3):
                        scan = next((alpha[v] for v, _ in p[:k]
                                     if v in guard and alpha[v] != L), L)
                        assert scan != D
                        if k == len(p) and scan == L:
                            assert alpha[0] in (p[-1][1], H)
                        stats["prefixes"] += 1
    print("four inputs, all named records", dict(stats))


def records():
    # Arbitrary nominal directions and orders. All prefix guards
    # through the slot preceding the last branching test.
    stats = Counter()
    sizes = (2, 1, 1, 3)
    for path in paths(sizes):
        if not path or path[-1][0] != 0:
            continue
        # Two different tags, each can be first needed at any
        # positive position or absent. Vary the truth of a pair
        # of inherited domains at each of those tags.
        n = len(path)
        for starts in product(range(1, n+2), repeat=2):
            for bits in product((True, False), repeat=4):
                active = [bits[0] and bits[1], bits[2] and bits[3]]
                k = next((i-1 for i in range(1, n+1)
                          if any(a == i and not active[l] for l, a in enumerate(starts))), n)
                for flags in product((False, True), repeat=2):
                    if any(f and not d for f, d in zip(flags, active)):
                        continue
                    for length in range(n+1):
                        if any(a <= length and not flags[l] for l, a in enumerate(starts)):
                            continue
                        assert length <= k
                        for C0 in thin(path[:k], 4):
                            scan = next((C0[v] for v, a in path[:length]
                                         if v and C0[v] != a), L)
                            assert scan in (L, H)
                            if length == n and scan == L:
                                assert C0[0] in (H, path[-1][1])
                                stats["take"] += 1
                            if length < n and k < n and C0[0] == D:
                                stats["short"] += 1
                            stats["compare"] += 1
    print("prefix payments", dict(stats))


def empty_probe():
    # A ground normal probe with two old opposed tags x,y and
    # one unary u. A repeated letter has its earlier assignment.
    # Model fixed projections by passage, since the tag is unary.
    stats = Counter()
    hole = 8
    for k in range(5):
        for word in product(range(3), repeat=k):
            for entries in product(range(3), repeat=3):
                def run(endpoint, replace):
                    for i in word:
                        v = replace if i < 2 and replace is not None else entries[i]
                        if v != L:
                            return v
                    return endpoint
                for end in (D, H, hole):
                    if run(end, None) == D:
                        continue
                    hit = run(end, H)
                    assert hit != D
                    if hit == hole:
                        assert not set(word) & {0, 1} and run(end, D) == hole
                        stats["passed"] += 1
                    else:
                        assert hit == H
                        stats["cleared"] += 1
    print("preliminary tests", dict(stats))


def limit():
    # Outside V shares U's earlier unary. The outside condition
    # already fails at a missing sibling for every nonempty path.
    def test(p, d, z, target):
        tree = branch(p, z, (2, 1), D)
        val = value(tree, (target, L))
        side = bapply(d, val, D) if target == L else bapply(d, D, val)
        return value(tree, (D, side))
    path = ((1, L), (0, L))
    all_paths = tuple(paths((2, 1)))
    assert test((), D, H, R) and not test((), D, D, R)
    assert [p for p in all_paths if test(p, D, H, R)] == [()]
    assert test(path, L, H, L) and not test(path, L, D, L)
    assert test(((1, L), (0, R)), R, H, R)
    # Empty words forced at u and f. All named options miss at f
    # on their first path test. P must start at f as u misses on B.
    for p in all_paths:
        if test(p, L, H, L) and not test(p, L, D, L):
            assert thin(p, 2)[0][0] == D
    print("shared initial unary rules out the specified subset scan")


if __name__ == "__main__":
    typed()
    probes()
    records()
    empty_probe()
    limit()
