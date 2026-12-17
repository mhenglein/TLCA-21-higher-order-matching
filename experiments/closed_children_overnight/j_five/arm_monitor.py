"""Bounded checks for arm_monitor.md. Standard library and local scripts, 3.9+."""
from collections import Counter
from itertools import product

from domains import thin
from merge import m
from prefix_cost import bapply, paths
from ray import branch, node, path_tests, value
from replay import I, K, S, arrow, lam, o, order
from rows import C, P, left, read, right
from siblings import D, H, L, R
from support import check_row

TY = arrow(C, P, o)
REST = [P, S]*3
TYPES = [TY, TY, arrow(*REST, o), o]


def data(i, b, g, p):
    miss, z = K(K(b)), K(b)

    def supply(swapped):
        def y(c, d):
            at_f = c(lam([o, o], lambda l, r: d(c(right, I), b)), z)
            at_u = c(miss, K(c(left, I)))
            return (c(left, I), c(right, z), at_u, at_f)[i ^ (swapped and i >= 2)]
        return lam([C, P], y)

    def e(f, u, h, v, k, a):
        return (g(lam([o], lambda t: f(u(h(v(k(a(t), b)), b)), b))),
                g(lam([o], lambda t: f(b, h(b, k(b, t))))),
                u(h(b, v(f(a(k(p, b)), b)))),
                f(b, u(v(k(b, a(h(p, b)))))))[i]

    return supply(False), supply(True), lam(REST, e), b


def raw(y, w, e):
    return y(lam([P, S], lambda f, u: w(lam([P, S], lambda h, v:
             y(lam([P, S], lambda k, a: e(f, u, h, v, k, a)), h)), f)), left)


def term(mode):
    def body(y, w, e, b):
        E = raw(y, w, e)
        if mode == "raw":
            return E
        miss = K(K(b))

        def step(n, older, saved, args):
            if n == 3:
                return e(*args)
            head = [y, w, y][n]
            # F and C for the pair use both inputs. Singleton
            # C1 pays only u then f, C2 pays only f.
            def outer(F, U):
                def first(B, T):
                    def second(A, Z):
                        def pair(W, V):
                            def fresh(f, u):
                                def new(l, r):
                                    special = T(V(l)) if mode != "early" else l
                                    z = F(f(special, E), f(E, r))
                                    return f(z, z)

                                def unary(t):
                                    z = U(t)
                                    return u(T(V(z)) if mode == "early" else z)

                                x, v = lam([o, o], new), lam([o], unary)
                                return step(n+1, x, B, args+[x, v])
                            return head(lam([P, S], fresh), older)
                        return head(lam([P, S], pair), saved)
                    return head(lam([P, S], second), saved)
                return head(lam([P, S], first), miss)
            return head(lam([P, S], outer), saved if mode != "lost" or n != 1 else miss)
        return step(0, left, left, [])
    return lam(TYPES, body)


def examples():
    assert [order(t) for t in TYPES] == [4, 4, 3, 1]
    for mode in ("raw", "arms", "early", "lost"):
        sol = term(mode)
        assert order(sol.ty) == 5
        for i in range(4):
            target = i < 2 or mode in ("raw", "arms") or (mode == "lost" and i == 3)
            row = read(lambda *xs: sol(*data(i, *xs)), int(i >= 2))
            check_row(row, target)
    print("16 typed alternating-call tests")


def named():
    # All possible sibling values d at each tester, including D,H,L,R.
    sizes = (2, 1)
    def test(p, at_u, d, z):
        tree = branch(p, z, sizes, D)
        if at_u:
            return value(tree, (D, value(tree, (L, L))))
        return value(tree, (bapply(d, value(tree, (R, L)), D), D))

    v, f, g = (1, L), (0, L), (0, R)
    for at_u, d in product((False, True), range(4)):
        actual = {p for p in paths(sizes)
                  if test(p, at_u, d, H) and not test(p, at_u, d, D)}
        expected = {(), (v,), (v, f)} if at_u else (
            {(), (g,), (g, v)} if d == L else {()})
        assert actual == expected, (at_u, d, actual)
    # Force the same L arm on a path in reverse order.
    def other(p, d, z):
        tree = branch(p, z, sizes, D)
        return value(tree, (bapply(d, value(tree, (L, L)), D), D))
    assert other((f, v), L, H) and not other((f, v), L, D)
    assert [p for p in paths(sizes) if other(p, D, H)] == [()]
    # At U the first test of every admissible path misses at f.
    assert all(thin(p, 2)[0][0] == D for p in paths(sizes) if test(p, True, D, H))
    print(8 * len(list(paths(sizes))), "named path tests and the same-arm limit")


def arm(y, h, F, w, monitors, early):
    first = h[y]
    if first < L:
        return first
    if early:
        for k in monitors:
            if k < L:
                return k
    result = m(first, F[y])
    if result < L:
        return result
    if w[y] > 1 and result > R:
        return H
    if not early:
        for k in monitors:
            if k < L:
                return k
    return result


def comparison():
    # Two branches of arities 2 and 3, two unaries, one ground.
    # Either class can transmit on both unaries. The ground
    # slot can be a last unextended hit.
    sizes = (2, 1, 3, 1, 0)
    n = len(sizes)
    stats = Counter()
    for p in paths(sizes[:-1]):
        for k, (w, a) in enumerate(p):
            if sizes[w] == 1 or any(j > R for _, j in p[:k+1]):
                continue
            # Scan at (w,a) after the arm test. A matching
            # prefix and an outside row receive different C tests.
            for on in (False, True):
                current = p if on else p[:k]+((w, L+R-a),)+p[k+1:]
                for l in range(len(current)+1):
                    r = current[:l]
                    need = on and l > k
                    paid = thin(p[:k+1] if need else (), n)
                    for last in [None]+[i for i in range(n) if i not in dict(r)]:
                        tail = H if last is None else node(last, *([D]*sizes[last]))
                        actual = branch(r, tail, sizes, D)
                        for F, h, C0 in product(thin(current, n),
                                                path_tests(r, last, sizes), paid):
                            def final(i):
                                word = []
                                if i == w and F[i] == a:
                                    word = [C0[j] for j, _ in p[:k]]
                                return arm(i, h, F, sizes, word, False)
                            z = [final(i) for i in range(n)]
                            assert value(actual, z) == H
                            if w in dict(r) and z[w] == a and all(
                                    z[i] == j for i, j in r[:k]):
                                assert need and C0[w] in (a, H)
                                stats["domain"] += 1
                            if not on and l > k and F[w] == L+R-a:
                                assert C0[w] == D
                                stats["bypass"] += 1
                            stats["check"] += 1
    print("arm at a branch", dict(stats))


def unselected():
    # Fresh h opposes F at an extra off-path projection.
    # The guard at the selected arm would miss, but is not read.
    sizes = (2,)
    F, h = (L,), (R,)
    assert arm(0, h, F, sizes, [D], False) == H
    assert arm(0, h, F, sizes, [D], True) == D
    # At two inputs with the same direction, F=h=L on
    # the outside. Even the late guard can fail there.
    assert arm(0, F, F, sizes, [D], False) == D
    print("2 early and late checks, 1 shared-arm failure")


if __name__ == "__main__":
    examples()
    named()
    comparison()
    unselected()
