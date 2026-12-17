"""Local finite controls for ordered_tags.md. Standard library, Python 3.9+."""
from collections import Counter
from itertools import product

from domains import thin
from merge import m
from prefix_cost import paths
from ray import branch, node, path_tests, value
from replay import I, K, S, arrow, lam, normal, o, order
from rows import C, P, left, read, right
from siblings import D, H, L, R
from support import check_row
from vectors import combine

TYPES = [arrow(arrow(P, o), o), arrow(C, P, o), C, o]


def data(i, uses, b, g, p):
    miss, z = K(K(b)), K(b)

    def w(c):
        return c([left, right, left, right][i])

    def y(c, d):
        u = lam([o], lambda a: d(a, b)) if uses else I
        return (c(left, u), c(right, z),
                c(miss, K(d(c(left, I), b))), c(miss, K(c(right, I))))[i]

    def e(f, u):
        return (g(lam([o], lambda a: f(u(a), b))),
                g(lam([o], lambda a: f(b, a))),
                u(f(p, b)), u(f(b, p)))[i]
    return lam([arrow(P, o)], w), lam([C, P], y), lam([P, S], e), b


def inside(w, e):
    q = lam([o, o], lambda l, r: w(lam([P], lambda x: x(l, r))))
    return e(q, I)


def guard(y, E, uses, z):
    return y(lam([P, S], lambda f, u: u(E if uses else z)),
             K(K(z if uses else E)))


def term(uses, mode):
    def body(w, y, e, b):
        E = inside(w, e)

        def one(x):
            if mode == "raw":
                return y(e, x)

            def joint(F, U):
                def fresh(f, u):
                    def unary(a):
                        tail = a if uses else U(U(a))
                        return u(guard(y, E, mode == "wrong" or uses, tail))
                    return e(combine(F, f, E), lam([o], unary))
                return y(lam([P, S], fresh), x)
            if uses:
                # Only U remains and reads x.
                return joint(x, I)
            # Only V remains. It has an empty Z.
            return y(lam([P, S], joint), K(K(b)) if mode == "miss" else x)
        return w(lam([P], one))
    return lam(TYPES, body)


def examples():
    assert [order(t) for t in TYPES] == [4, 4, 3, 1]
    for uses in (False, True):
        for mode in ("raw", "gate", "miss", "wrong") if not uses else ("raw", "gate"):
            a = term(uses, mode)
            assert order(a.ty) == 5
            for i in range(4):
                ok = not (mode == "wrong" and i == 0)
                check_row(read(lambda *args: a(*data(i, uses, *args)), int(i >= 2)), ok)
        for i in range(4):
            def open_term(b, p, z):
                w, y, e, b = data(i, uses, b, lam([S], lambda a: b), p)
                return guard(y, inside(w, e), uses, z)
            k = [2, 0, 2 if uses else 1, 1 if uses else 2][i]
            assert normal(lam([o]*3, open_term)) == normal(lam([o]*3, lambda *v: v[k]))
    print("24 typed rows, 8 open terms")


def gate_words():
    words = [w for n in range(4) for w in product(range(3), repeat=n)]
    counts = Counter()
    z = 8

    def result(w, x, depends):
        endpoint, new = (H, z) if depends else (z, H)
        for k in reversed(w):
            if k == x:
                endpoint = new
        return endpoint

    for dark, p, q in product(words, repeat=3):
        if set(p) == set(q):
            counts["equal"] += 1
            continue
        for x in set(p) ^ set(q):
            depends = x in dark
            assert result(dark, x, depends) == z
            assert {result(w, x, depends) for w in (p, q)} == {z, H}
            counts["present" if depends else "absent"] += 1
    print("tag words", dict(counts))


def kind(p, q):
    slots = [k for k, _ in p]
    other = [k for k, _ in q]
    if 1 not in slots or slots[-1] == 1:
        return 1
    if slots[0] == 1 and (1 not in other or other[0] == 1):
        return 2
    return 3


def ordered():
    # Vary orders and arities in both groups. The three cases
    # give a monitor at no slots, the unary alone or all slots.
    sizes = (2, 1, 3)
    pool = list(paths(sizes))
    stats = Counter()
    for p, q in product(pool, repeat=2):
        k1, k2 = kind(p, q), kind(q, p)
        if k1 == k2 == 3:
            stats["both"] += 1
            continue
        stats["orders"] += 1
        field = [i for i, j in p]
        for paid in range(len(p)+1):
            # No intermediate lengths necessary after the first branch.
            if paid and paid < len(p) and not (paid == 1 and p[0][0] == 1):
                continue
            tests = thin(p[:paid], len(sizes))
            for length in range(paid+1):
                path = p[:length]
                # Case 2 is required to have paid only through u,
                # even if the current joint key paid further.
                unaries = [D]
                if 2 in (k1, k2) and 1 in dict(path):
                    assert path[0][0] == 1
                    unaries = [H, L]
                # Test an arbitrary independent joint monitor as well.
                earlier = tests if 3 in (k1, k2) else (None,)
                for final in [None]+[i for i in range(len(sizes)) if i not in dict(path)]:
                    end = H if final is None else node(final, *([D]*sizes[final]))
                    actual = branch(path, end, sizes, D)
                    for F, old, u, h in product(tests, earlier, unaries,
                                                path_tests(path, final, sizes)):
                        new = []
                        for i in range(len(sizes)):
                            a = h[i]
                            if a >= L:
                                if i == 1 and 2 in (k1, k2):
                                    a = u
                                if a >= L and old is not None and old[i] < L:
                                    a = old[i]
                                if a >= L:
                                    a = m(a, F[i])
                                if a == R+1:
                                    a = H
                            new.append(a)
                        # An off-path projection of h or an extra
                        # arm is always a constant hit, never read.
                        assert value(actual, new) == H
                        for i, j in path:
                            if new[i] == H:
                                break
                            assert new[i] == j
                            if i == 1 or 1 not in field[:field.index(i)]:
                                continue
                            assert k1 != 1
                            assert (u if k1 == 2 else old[1]) == L
                            stats["project"] += 1
                        stats["compare"] += 1

        for i, j in p:
            if i == 1 or j not in (L, R):
                continue
            before = field[:field.index(i)]
            for C0 in thin(p, len(sizes)):
                if 1 in before and C0[1] != L:
                    continue
                label = next((C0[v] for v in before if v != 1 and C0[v] < L), C0[i])
                assert label in (j, H)
                stats["label"] += 1
    assert stats["both"] > 0 < stats["project"]
    print("ordered comparisons", dict(stats))


def truncations():
    # A is constantly E. Include all stopped and
    # continued fresh tests of an occurrence of u.
    sizes = (2, 1, 3)
    checks = 0
    for p in paths(sizes):
        if 1 in dict(p):
            continue
        for F, h in product(thin(p, 3), path_tests(p+((1, L),), None, sizes)):
            actual = branch(p, node(1, D), sizes, D)
            new = [H if i == 1 and a >= L else m(a, F[i]) for i, a in enumerate(h)]
            assert value(actual, new) == H
            checks += 1
    print(checks, "truncations")


def reverse():
    # Two heads, both with a single binary and a single unary.
    # c D (K (c L I)) on one group, c R I on the other.
    def named(swap):
        def test(j, path, z):
            tree = branch(path, z, (2, 1), D)
            return value(tree, (R, L)) if j ^ swap else value(tree, (D, value(tree, (L, L))))
        return [[p for p in paths((2, 1)) if test(j, p, H) and not test(j, p, D)]
                for j in range(2)]

    def required(head):
        return {i for p in product(*head) for i in range(2) if kind(p[i], p[1-i]) == 3}

    assert required(named(0)) == {0} and required(named(1)) == {1}
    # Monitoring just an unavailable unary can fail.
    tree = node(0, D, node(1, H))
    C0, F = (H, D), (R, L)
    assert C0 in thin(((0, R), (1, L)), 2)
    assert value(tree, (F[0], C0[1])) == D
    assert value(tree, (C0[0], C0[1])) == H
    print("opposite priority requirements and an earlier hit")


if __name__ == "__main__":
    examples()
    gate_words()
    ordered()
    truncations()
    reverse()
