"""Typed and finite checks for short_save.md, Python 3.9+."""
from collections import Counter
from itertools import product

from merge import m
from ray import mask, path_tests, profiles, ray, value
from replay import I, K, S, arrow, lam, normal, o, order
from rows import P, PAIRS, at, left, read, right
from siblings import D, H, L, R, WIDTHS, TREES, forces, table
from support import check_row


def examples():
    args = [P, S, S, S]
    cty, ety = arrow(*args, o), arrow(*args, *args, o)
    yty = arrow(cty, P, o)
    assert [order(t) for t in (cty, yty, ety)] == [3, 4, 3]

    def term(mode):
        def body(y, e, b):
            bad = K(K(b))
            if mode == "old":
                return y(lam(args, lambda *one: y(lam(args, lambda *two: e(*one, *two)),
                                                   left)), bad)
            aux = e(left, I, I, I, left, I, I, I)

            def store(k, q, s, t):
                def names(f, a, u, v, again):
                    def fg(l, r):
                        p = k(f(l, aux), f(aux, r))
                        if again:
                            p = q(p)
                        return lam([o], lambda z: f(z, z))(p)

                    def both(w, big):
                        return lam([o], lambda z: w(big(z)))

                    if not again:
                        return lam([o, o], fg), both(a, q), both(u, s), both(v, t)
                    return (lam([o, o], fg), a, lam([o], lambda z: u(q(s(z)))),
                            both(v, t) if mode == "long" else v)

                def inner(*one):
                    return y(lam(args, lambda *two: e(*names(*one, False),
                                                      *names(*two, True))), left)
                return y(lam(args, inner), bad)
            return y(lam(args, store), bad)
        out = lam([yty, ety, o], body)
        assert order(out.ty) == 5
        return out

    def tests(i, b, g, p):
        def y(c, d):
            z = K(b)
            return (c(left, I, z, I), c(K(z), K(c(right, I, z, I)), z, z),
                    c(left, I, I, lam([o], lambda v: d(v, b))), c(left, I, I, z))[i]

        def e(f, a, u, v, h, q, s, t):
            before_a = g(lam([o], lambda z: f(a(v(h(q(t(z)), b))), b)))
            before_b = a(v(q(t(g(lam([o], lambda z: f(b, h(b, z))))))))
            return (before_a, before_b, a(u(f(q(s(h(t(p), b))), b))),
                    a(u(f(q(s(h(p, b))), b))))[i]
        return lam([cty, P], y), lam(args + args, e), b

    for mode in ("old", "short", "long"):
        body = term(mode)
        for i in range(4):
            check_row(read(lambda *vs: body(*tests(i, *vs)), int(i >= 2)),
                      mode != "long" or i != 2)

    # At T the last slot is read on just the longer probe.
    for last, extend in product((False, True), repeat=2):
        def test(b, p, z):
            y = tests(2, b, lam([S], lambda w: w(b)), p)[0]
            c = lam(args, lambda f, a, u, v: a(u(f(v(z) if extend else z, p))))
            return y(c, left if last else K(K(b)))
        assert normal(lam([o]*3, test)) == normal(
            lam([o]*3, lambda b, p, z: z if last or not extend else b))
    print("two calls: 12 closed successes/failures and four open probes")


def combine(us, shared, a, b):
    # Saved prefix H at a shared unary is deferred to the next
    # nonshared unary or to f. F is slot zero, u's have indices 1...
    saved = L
    out = list(b)
    for i in us:
        if i in shared:
            saved = m(saved, a[i])
        else:
            out[i] = m(b[i], m(saved, a[i]))
    out[0] = m(b[0], a[0] if saved == L else saved)
    return tuple(out)


def probe_tests(path, slot, avoid):
    # T_path(slot p ... p), except b at the indicated arm.
    tests = path_tests(path, slot, WIDTHS)
    for k in range(L, L + WIDTHS[slot]):
        if k != avoid:
            v = list(tests[-1])
            v[slot] = k
            tests.append(tuple(v))
    return tests


def start(path, a, base):
    for pos, (i, j) in enumerate(path):
        if a[i] != j:
            assert a[i] != D
            return probe_tests(path[:pos], i, a[i])
    return base


def later(c, path, a, base):
    if 0 not in dict(path):
        return base
    pos = next(k for k, v in enumerate(path) if v[0] == 0)
    if a[0] != dict(path)[0]:
        return probe_tests(path[:pos], 0, a[0])
    return [b for b in PAIRS if value(c, b)]


def check_tables():
    # Compare the prescribed fresh tests with all 24 possible replies.
    # The supply includes the fixed siblings of the current inner call.
    # No relationship with the old inner supply is used.
    stats = Counter()
    for y in profiles(True):
        accepted = table(y)
        for c in TREES:
            if not y(mask(c, PAIRS)):
                continue
            path, last, base = ray([c], y, WIDTHS, PAIRS)
            path = tuple(path)
            stats['successes'] += 1
            # Allow a longer saved prefix from another row at this input.
            # Even allow extensions not realizable with these siblings.
            if 0 not in dict(path):
                extras = [((1, L),), ((0, L),), ((0, R),),
                          ((1, L), (0, L)), ((1, L), (0, R))]
                prefixes = {path} | {p for p in extras if p[:len(path)] == path}
            else:
                pos = next(i for i, v in enumerate(path) if v[0] == 0)
                prefixes = {path[:pos+1]}
            for pre in prefixes:
                pi = max(pre, path, key=len)
                for a in path_tests(pi, None, WIDTHS):
                    tests = start(path, a, base)
                    assert forces(sum(at(*b) for b in tests)) <= accepted
                    for b in tests:
                        entries = tuple(m(z, x) for x, z in zip(a, b))
                        pruned = tuple(v if v < L or v == dict(path).get(i) else D
                                       for i, v in enumerate(entries))
                        assert value(c, pruned), (path, pi, c, a, b)
                        stats['placement'] += 1
                for a in path_tests(pre, None, WIDTHS):
                    tests = later(c, path, a, base)
                    assert forces(sum(at(*b) for b in tests)) <= accepted
                    for b in tests:
                        for shared in (set(), {1}):
                            us = [1] if pre and pre[0][0] == 1 else []
                            f, u = combine(us, shared, a, b)
                            if f >= L and f != dict(path).get(0):
                                f = D
                            assert value(c, (f, u)), (path, pre, c, a, b)
                            stats['reuse'] += 1
    assert stats == dict(successes=1152, placement=13904, reuse=33328)
    print("binary and unary", dict(stats))


def delayed():
    # Within the prefix tests, any fresh coordinate can already be
    # a miss. Compare the original hit positions on every short row.
    us = tuple(range(1, 6))
    routes = tuple(range(2, 7))
    stats = Counter()

    def first(w):
        return next((i for i, x in enumerate(w) if x != L), len(w))

    masks = [tuple(i for i, k in zip(us, v) if k) for v in product(range(2), repeat=5)]
    prefixes = [((L,) * i + (H,) + (D,) * (4-i)) for i in range(5)]
    for shared in masks:
        for prefix, b in product(prefixes+[(L,)*5], product(range(3), repeat=5)):
            hit = first(b)
            old = (D,) + prefix
            fresh = (D,) + b
            run = combine(us, shared, old, fresh)[1:]
            pos = first(run)
            # Truncation to p is good after any passing prefix.
            # Stopping at a fresh H must give a hit no later.
            assert pos >= hit or run[pos] == H
            if hit < 5 and b[hit] == H:
                assert pos <= hit and run[pos] == H
            if hit == 5 and H in prefix:
                assert (H if pos < hit and run[pos] == H else
                        combine(us, shared, old, (L,) + b)[0]) == H
            stats['prefixes'] += 1
        # The first branch has three arms, the second has five.
        for j in (L, R, R+1):
            for a in path_tests(tuple((i, L) for i in us) + ((0, j),),
                                None, (3,) + (1,)*5):
                for beta in (H, L, R, R+1):
                    if a[0] >= L and a[0] != j and beta == a[0]:
                        continue
                    out = combine(us, shared, a, (beta,) + (L,)*5)
                    stop = next((x for x in out[1:] + out[:1] if x < L), None)
                    assert stop != D
                    if stop == H:
                        stats['stopped'] += 1
                        continue
                    assert out[0] == j == a[0] == beta
                    for direction, k in product(routes, range(7)):
                        # Every possible routing of j to a second-slot
                        # projection, and each received second-slot entry.
                        actual = m(k, direction)
                        assert actual == k or actual == H
                        assert actual < L or actual == direction
                        stats['second'] += 1
        # All W letters pass both quiet tuples. Unshared ones can
        # be absent, even before a later mandatory letter.
        for b in product((D, L), repeat=5):
            if any(b[i-1] == D for i in shared):
                continue
            for arm in (L, R):
                q = (arm,) + b
                assert combine(us, shared, q, q) == q
                stats['quiet'] += 1
    # An omitted guard can turn an early stop into a miss.
    a, b = (D, H, D), (L, L, L)
    assert combine((1, 2), (1,), a, b)[2] == H
    assert m(b[2], a[2]) == D
    assert stats == dict(prefixes=46656, stopped=3168, second=3360, quiet=486)
    print("five unaries", dict(stats))


if __name__ == '__main__':
    examples()
    check_tables()
    delayed()
