"""Local checks for recheck.md. Python 3.9+, no external packages."""
from collections import Counter
from itertools import product

from anchors import MIXED, REST, globals_at
from domains import thin
from merge import m
from ray import branch, node, path_tests, value
from replay import I, K, S, lam, o, order
from rows import C, P, left, read, right
from siblings import D, H, L, R
from support import check_row


def inputs(i, b, g, p):
    A, B = globals_at(i, b, g, p)[:2]

    def y(c, d, j):
        miss = K(K(b))
        if i < 2:
            return c(lam([o, o], lambda l, r: c(miss, K((l, r)[i]))), I)
        if i == 2:
            return c(miss, K(d(c(left, I), b)))
        return c(lam([o, o], lambda l, r: j(b, r)), K(b))

    def e(x, s, r, t, f, u, h, v):
        return (u(v(g(lam([o], lambda z: x(s(r(f(h(z, b), b), b)), b))))),
                u(v(g(lam([o], lambda z: x(b, r(b, t(f(b, h(b, z))))))))),
                s(t(u(f(v(h(p, b)), b)))),
                s(t(f(b, h(b, p)))))[i]
    return A, B, lam([C, P, P], y), lam(REST, e), b


def body(mode):
    def build(A, B, y, e, b):
        def raw(x, s, r, t):
            return y(lam([P, S], lambda f, u:
                     y(lam([P, S], lambda h, v:
                       e(x, s, r, t, f, u, h, v)), f, f)), x, r)

        E = A(lam([P, S], lambda x, s:
              B(lam([P, S], lambda r, t: raw(x, s, r, t)))))
        if mode == "raw":
            return E

        def start(x, s, r, t):
            def step(n, saved, test, fresh_sibs, args):
                if n == 2:
                    return e(*args)

                def outer(F, U):
                    # Always the joint block of the first placement.
                    guard = test if n else U

                    def fresh(f, u):
                        def binary(l, q):
                            a = guard(l)
                            if mode == "extra":
                                q = guard(q)
                            z = F(f(s(a), E), f(E, t(q)))
                            return f(z, z)

                        branch0 = lam([o, o], binary)
                        def unary(z):
                            if mode == "no joint" and n == 0:
                                return u(z)
                            if mode == "no fresh" and n == 0:
                                return U(z)
                            return u(U(z))
                        un = lam([o], unary)
                        return step(n+1, F, guard, [branch0]*2, args+[branch0, un])
                    return y(lam([P, S], fresh), *fresh_sibs)

                old = {"wrong A": x, "wrong B": r}.get(mode, saved)
                return y(lam([P, S], outer), *([old]*2 if n else [x, r]))
            return step(0, None, None, [x, r], [x, s, r, t])
        return A(lam([P, S], lambda x, s:
                 B(lam([P, S], lambda r, t: start(x, s, r, t)))))
    return lam(MIXED, build)


def typed():
    assert [order(t) for t in MIXED] == [4, 4, 4, 3, 1]
    cases = {"raw": (), "good": (), "extra": (3,), "no joint": (0, 1, 2),
             "no fresh": (0, 1, 2), "wrong A": (3,), "wrong B": (2,)}
    for mode, errors in cases.items():
        candidate = body(mode)
        assert order(candidate.ty) == 5
        for i in range(4):
            row = read(lambda *xs: candidate(*inputs(i, *xs)), int(i >= 2))
            check_row(row, i not in errors)

    for side, early, outer in product((0, 1), repeat=3):
        def probe(b, g, p):
            def test(f, u):
                z = g(lam([o], lambda v: f(*((v, b), (b, v))[side])))
                return u(z) if early else z
            c = lam([P, S], test)
            if outer:
                return inputs(side, b, g, p)[2](c, left, right)
            return c((left, right)[side], I)
        check_row(read(probe, 0), bool(early or not outer))
    print(4 * len(cases), "nested rows and 8 quiet tests")


def scan(word, z):
    return next((x for x in word if x < L), z)


def prefix(v, C):
    return [C[i] for i, _ in v[:-1]]


def readings():
    # Each list ends at the binary or ternary slot carrying its choice.
    # L and R are directions. Ternary arm 4 is never a quiet arm.
    return [((3, L),), ((1, L), (3, L)), ((0, L), (1, L), (3, L)),
            ((2, L), (0, L), (1, L), (3, L))]


def chain():
    counts = Counter()
    # Test successive rechecks on one direction at a time. At one
    # index the first payment may stop early. Later payments may
    # be empty or partial on that same row.
    for arm in (L, R):
        other = L+R-arm
        directions = ((arm, arm), (other, other))
        for a, b, c in product(readings(), repeat=3):
            def orient(v):
                return tuple((i, arm if i in (1, 3) else j) for i, j in v)
            pa, pb, pc = map(orient, (a, b, c))
            for u in (L, H):
                for F in thin(pa if u == L else (), 4):
                    w = [u]+prefix(pa, F)
                    g = scan(w, L)
                    assert g in (H, L)
                    assert g == H or F[3] in (arm, H)
                    for l in ([len(pb)] if g == L else range(len(pb)+1)):
                        for G in thin(pb[:l], 4):
                            v = w+prefix(pb, G)
                            gg = scan(v, L)
                            assert gg in (L, H)
                            assert gg == H or G[3] in (arm, H)
                            for k in ([len(pc)] if gg == L else range(len(pc)+1)):
                                for Q in thin(pc[:k], 4):
                                    s = v+prefix(pc, Q)
                                    q = scan(s, L)
                                    assert q in (L, H)
                                    assert q == H or Q[3] in (arm, H)
                                    counts["rows"] += 1
                                    counts["pass"] += q == L
                                    counts["saved hit"] += q == L and Q[3] == H
                                    counts["citation needed"] += scan(prefix(pc, Q), L) == D
                                    # On quiet data every required diagonal projects.
                                    for direction, direction0 in directions:
                                        quiet = (L, direction, L, direction0)
                                        assert scan(prefix(pc, quiet), L) == L
    print("three consecutive checks", dict(counts))


def reuse():
    sizes = (1, 2, 1, 3)
    counts = Counter()
    for p, q, a in product(readings(), readings(), (L, R)):
        def orient(xs):
            return tuple((i, a if i in (1, 3) else j) for i, j in xs)
        old, current = orient(p), orient(q)
        for k in range(len(current)+1):
            r = current[:k]
            for last in [None]+[i for i in range(4) if i not in dict(r)]:
                end = H if last is None else node(last, *([D]*sizes[last]))
                actual = branch(r, end, sizes, D)
                for saved, F, h in product(thin(old, 4), thin(current, 4),
                                             path_tests(r, last, sizes)):
                    z = [m(y, x) for x, y in zip(F, h)]
                    if z[3] >= L:
                        z[3] = scan(prefix(old, saved), z[3])
                    assert value(actual, z) == H
                    counts["tests"] += 1
                    if k == len(current) and all(z[i] == j for i, j in current):
                        assert saved[3] in (H, a)
                        assert all(saved[i] == j for i, j in old[:-1])
                        counts["passed"] += 1
                        counts["unrelated paths"] += p != q
    print("reuse at a new call", dict(counts))

    # A label whose first payment was empty because a test hit.
    # Dropping the citation can introduce a miss, even at a later agreement.
    failed = thin((), 4)[0]
    assert scan(prefix(readings()[-1], failed), L) == D
    assert scan([H]+prefix(readings()[-1], failed), L) == H


if __name__ == "__main__":
    typed()
    chain()
    reuse()
