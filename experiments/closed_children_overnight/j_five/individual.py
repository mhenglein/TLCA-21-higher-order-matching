"""Controls for individual.md. Standard library and local checks, Python 3.9+."""
from collections import Counter
from itertools import permutations, product

from merge import m
from ray import mask, path_tests, profiles, ray, value
from replay import I, K, S, arrow, lam, normal, o, order
from rows import C, P, PAIRS, at, left, read, right
from short_save import start
from siblings import D, H, L, R, TREES, WIDTHS, forces, table
from support import check_row

BIND = [P, S, S]
REST = [P, S]
TYPES = [arrow(arrow(*BIND, o), o), arrow(C, P, o), arrow(*BIND, *REST, o), o]


def data(i, b, g, p):
    miss, z = K(K(b)), K(b)

    def w(c):
        return (c(left, I, I), c(miss, z, K(c(right, I, I))),
                c(miss, K(c(left, I, z)), z), c(right, z, z))[i]

    def y(c, d):
        return (c(d, I), c(miss, K(c(d, I))), c(d, z), c(right, z))[i]

    def e(x, s, v, f, u):
        return (g(lam([o], lambda a: f(s(v(u(a))), b))),
                v(u(g(lam([o], lambda a: f(b, s(a)))))),
                s(f(p, b)), x(b, f(b, p)))[i]

    return (lam([arrow(*BIND, o)], w), lam([C, P], y),
            lam(BIND + REST, e), b)


def answer(y, e):
    return e(right, I, I, lam([o, o], lambda l, r:
             y(lam(REST, lambda f, u: f(l, r)), left)), I)


def individual(w, y, e, b, saved, s):
    # Ordinary answer at both inside inputs. No direct use of the pin.
    hit = answer(y, e)
    zero = K(K(hit))

    def binary(l, r):
        a = w(lam(BIND, lambda x, t, v: t(x(l, hit))))
        d = y(lam(REST, lambda f, u: e(zero, K(hit), K(r), f, u)), zero)
        return s(saved(a, d))

    return lam([o, o], binary)


def witness(mode):
    def body(w, y, e, b):
        def raw(x, s, v):
            return y(lam(REST, lambda f, u: e(x, s, v, f, u)), x)
        if mode == 'raw':
            return w(lam(BIND, raw))
        hit = answer(y, e)

        def n(saved, fresh):
            return lam([o, o], lambda l, r: fresh(
                saved(fresh(l, hit), fresh(hit, r)),
                saved(fresh(l, hit), fresh(hit, r))))

        def unary(saved, fresh):
            return lam([o], lambda z: fresh(saved(z)))

        def first(X, a, v0):
            def again(x, s, v):
                d = n(X, x)
                sel = individual(w, y, e, b, X, a)
                s0, v1 = unary(a, s), unary(v0, v)

                def second(F, u0):
                    return y(lam(REST, lambda f, u: e(d, s0, v1, n(F, f),
                                                        unary(u0, u))), d)
                return y(lam(REST, second), sel)
            return w(lam(BIND, again))
        return w(lam(BIND, first))
    return lam(TYPES, body)


def examples():
    assert [order(x) for x in TYPES] == [4, 4, 3, 1]
    for mode in ('raw', 'saved'):
        term = witness(mode)
        assert order(term.ty) == 5
        for i in range(4):
            check_row(read(lambda *args: term(*data(i, *args)), int(i >= 2)), True)

    # Inputs to the first saved block: two quiet, then the four
    # minimal positives of s (x p p) plus the other inside input.
    rows = [(0, L, L, 1), (1, R, L, 2), (2, D, H, 3),
            (2, H, L, 3), (2, L, L, 1), (2, R, L, 3), (3, R, D, 0)]

    for i, slot, tag, output in rows:
        def probe(b, l, r, p):
            args = data(i, b, lam([S], lambda k: b), p)
            x, s = [K(K(b)), K(K(p)), left, right][slot], [K(b), K(p), I][tag]
            d = individual(*args, x, s)
            return d(l, r)

        assert normal(lam([o]*4, probe)) == normal(
            lam([o]*4, lambda *xs: xs[output])), (i, slot, tag, output)

    # At s=H the first f-probe loses its name if x is simply missed.
    # On the other inside input y ignores its second argument.
    for i, want in [(2, 0), (3, 2)]:
        def test(b, l, r, p):
            _, y, _, _ = data(i, b, lam([S], lambda k: b), p)
            return y(lam(REST, lambda f, u: f(l, r)), K(K(b)))
        assert normal(lam([o]*4, test)) == normal(
            lam([o]*4, lambda *xs: xs[want]))

    for i, ans in [(2, 1), (3, 2)]:
        def separate(b, l, r):
            _, y, _, _ = data(i, b, lam([S], lambda k: b), b)
            return y(lam(REST, lambda f, u: f(l, r)), left)
        assert normal(lam([o]*3, separate)) == normal(
            lam([o]*3, lambda *xs: xs[ans]))
    print('two sets: 8 closed conversions, 7 selector outputs, 4 other open tests')


def individual_probes():
    # No sibling, three paths on f: d1 needs L, d2 needs R after v.
    # At t: s first, then f at L and the later ternary at its third arm.
    ternary = arrow(o, o, o, o)
    fs = [lam([o]*3, lambda *xs: xs[k]) for k in range(3)]
    args = [P, S, S, ternary]
    shape = arrow(*args, o)

    def head(i, b):
        def y(c):
            return (c(left, I, I, fs[0]),
                    c(K(K(b)), K(b), K(c(right, I, I, fs[1])), K(K(K(b)))),
                    c(K(K(b)), K(c(left, I, K(b), fs[2])), K(b), K(K(K(b)))))[i]
        return lam([shape], y)

    def control(i, F, u, b, p, a, d, z):
        y = head(i, b)
        e = b if i < 2 else p
        # The d1 guard via its first disagreement with the target prefix.
        # Its own direction at the ternary is the first arm.
        one = y(lam(args, lambda f, s, v, k: s(f(k(a, b, e), b))))
        # d2 reaches v, while the inside callback reads s first.
        probe = lam([S, S], lambda s, v: (b, v(b), s(b))[i])
        two = probe(K(e), K(d))
        return u(F(one, two))

    for i, k in [(0, 2), (1, 3)]:
        def term(b, p, a, d, z):
            return control(i, (left, right)[i], I, b, p, a, d, z)
        assert normal(lam([o]*5, term)) == normal(lam([o]*5, lambda *xs: xs[k]))
    path = ((1, L), (0, L), (3, R+1))
    for F, u, v, k in path_tests(path, None, (2, 1, 1, 3)):
        def term(b, p, a, d, z):
            return control(2, (K(K(b)), K(K(p)), left, right)[F], (K(b), K(p), I)[u],
                           b, p, a, d, z)
        assert normal(lam([o]*5, term)) == normal(lam([o]*5, lambda b, p, *xs: p))
    # If the before unary is not available, even consulting F[U] at
    # the outside can lose the required dark answer.
    def miss(b, p, a, d, z):
        return control(0, left, K(b), b, p, a, d, z)
    assert normal(lam([o]*5, miss)) == normal(lam([o]*5, lambda b, *xs: b))
    print('ternary: two quiet, seven saved tests and one absent unary')


def joint_checks():
    # At the extra outer call the first retained tuple can be shorter
    # than the recorded input path. Compose both with the fresh tuple.
    stats = Counter()
    prefixes = [(), ((1, L),)]
    for j in (L, R):
        prefixes.extend([((0, j),), ((1, L), (0, j)), ((0, j), (1, L))])
    for y in profiles(True):
        truth = table(y)
        for c in TREES:
            if not y(mask(c, PAIRS)):
                continue
            stats['successes'] += 1
            path, last, base = ray([c], y, WIDTHS, PAIRS)
            path = tuple(path)
            for longer in prefixes:
                if longer[:len(path)] != path:
                    continue
                for older in path_tests(path, None, WIDTHS):
                    for saved in path_tests(longer, None, WIDTHS):
                        r = tuple(m(x, z) for x, z in zip(saved, older))
                        tests = start(path, r, base)
                        assert forces(sum(at(*v) for v in tests)) <= truth
                        for fresh in tests:
                            out = tuple(m(h, a) for h, a in zip(fresh, r))
                            thin = tuple(v if v < L or dict(path).get(i) == v
                                         else D for i, v in enumerate(out))
                            assert value(c, thin)
                            stats['triples'] += 1
                            stats['longer'] += longer != path
    assert stats == dict(successes=1152, triples=55968, longer=32848)
    print('saved twice', dict(stats))


def path_checks():
    # Two unaries, one binary and one ternary. All relative orders,
    # opposite quiet projections and independent directional demands.
    sizes = (1, 1, 2, 3)
    orders = [()] + [u for n in (1, 2) for u in permutations((0, 1), n)]
    count = Counter()

    for n in range(1, 5):
        for seq in permutations(range(4), n):
            if seq[-1] < 2:
                continue
            f = next(j for j in seq if j >= 2)
            other = seq[-1]
            us = seq[:seq.index(f)]
            for chosen in product(*(range(L, L+sizes[j]) for j in seq)):
                path = tuple(zip(seq, chosen))
                aa = path_tests(path, None, sizes)
                j = chosen[-1]
                for a0, b0 in permutations(range(L, L+sizes[2]), 2):
                    for a1, b1 in permutations(range(L, L+sizes[3]), 2):
                        delta = [(L, L, a0, a1), (L, L, b0, b1)]
                        # Code for the two separate tests. At d_i
                        # the matching arm must carry that input's answer.
                        # On the inside path the first mismatch supplies H.
                        for i, d in enumerate(delta):
                            for w in orders:
                                if us[:len(w)] == w:
                                    test = next((k for k, a in path if d[k] != a), None)
                                    out = H if test is not None else d[other]
                                    count['arms'] += 1
                                else:
                                    k = next(k for k, a in enumerate(w)
                                             if k == len(us) or us[k] != a)
                                    assert w[k] != seq[k]
                                    out = H
                                    count['head'] += 1
                                assert out in (H, j)
                                assert d[f] == delta[i][f] != delta[1-i][f]
                        for ab in product(*[(H, j) if j == d[other] else (H,)
                                            for d in delta]):
                            for a in aa:
                                # F[U] then F_f, including appearances where
                                # a later required slot is absent altogether.
                                stop = next((a[k] for k in us if a[k] != L), a[f])
                                val = stop
                                if stop >= L:
                                    val = next((ab[i] for i in (0, 1)
                                                if stop == delta[i][f]), H)
                                assert val in (H, j)
                                count['saved'] += 1
                                count['later_missing'] += a[other] == D and f != other
    assert count == dict(arms=6792, head=12048, saved=24216, later_missing=11616)
    print('first and later slots', dict(count))


if __name__ == '__main__':
    examples()
    individual_probes()
    joint_checks()
    path_checks()
