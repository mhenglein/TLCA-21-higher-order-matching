"""Controls for anchors.md, Python 3.9+, standard library and local scripts."""
from collections import Counter
from itertools import product

from domains import thin
from merge import m
from prefix_cost import bapply, paths
from ray import branch, node, path_tests, value
from replay import I, K, S, arrow, lam, o, order
from rows import C, P, Y, left, read, right
from siblings import D, H, L, R
from support import check_row

TY = arrow(C, P, o)
REST = [P, S]*4
TYPES = [Y, Y, TY, TY, arrow(*REST, o), o]


def globals_at(i, b, g, p):
    z, miss = K(b), K(K(b))

    def initial(side):
        def place(c):
            if i < 2:
                return c((left, right)[i], I if i == side else z)
            return c(miss, K(c((left, right)[side], I)))
        return lam([C], place)

    def slot(swap):
        def y(c, d):
            first_u = c(miss, K(c(left, I)))
            first_f = c(lam([o, o], lambda l, r: d(l, b)), lam([o], lambda v: d(v, b)))
            return (c(d, I), c(d, z), first_u, first_f)[i ^ (i >= 2 and swap)]
        return lam([C, P], y)

    def e(x, s, f, u, h, v, k, a):
        return (g(lam([o], lambda z: x(s(f(u(h(v(k(a(z), b)), b)), b)), b))),
                g(lam([o], lambda z: x(b, f(b, h(b, k(b, z)))))),
                s(u(h(v(f(a(k(p, b)), b)), b))),
                s(f(u(v(k(a(h(p, b)), b))), b)))[i]

    return initial(0), initial(1), slot(False), slot(True), lam(REST, e), b


def raw(z, y, w, e):
    return z(lam([P, S], lambda x, s:
             y(lam([P, S], lambda f, u:
               w(lam([P, S], lambda h, v:
                 y(lam([P, S], lambda k, a:
                   e(x, s, f, u, h, v, k, a)), h)), f)), x)))


def solution(mode):
    def body(A, B, y, w, e, b):
        E = raw(A, y, w, e)
        if mode == "raw":
            return E

        def step(n, p, q, ua, ub, args):
            if n == 4:
                return e(*args)
            y0 = [A, y, w, y][n]

            def outer(F, U):
                def fresh(f, u):
                    def new(l, r):
                        z = F(f(ua(l), E), f(E, ub(r)))
                        return f(z, z)
                    x = lam([o, o], new)
                    t = lam([o], lambda z: u(U(ua(z))))
                    return step(n+1, p, q, ua, ub, args+[x, t])
                return y0(lam([P, S], fresh), *([args[-2]] if n else []))

            choice = p
            if mode == "bad" + str(n):
                choice = K(K(b))
            if mode == "swap" + str(n):
                choice = q
            return y0(lam([P, S], outer), *([choice] if n else []))

        return A(lam([P, S], lambda x, u:
                 B(lam([P, S], lambda h, v:
                   step(0, x, h, u, v, [])))))
    return lam(TYPES, body)


def samples():
    assert [order(t) for t in TYPES] == [4, 4, 4, 4, 3, 1]
    modes = ["raw", "good", "bad1", "bad2", "bad3", "swap1", "swap2", "swap3"]
    for mode in modes:
        t = solution(mode)
        assert order(t.ty) == 5
        for i in range(4):
            row = read(lambda *xs: t(*globals_at(i, *xs)), int(i >= 2))
            expected = (mode in ("raw", "good") or
                        (i < 2 and mode.startswith("swap")) or
                        (i >= 2 and i != 2 + int(mode[-1]) % 2))
            check_row(row, expected)
    print(4 * len(modes), "typed tests at four calls")

TWO = arrow(C, P, P, o)
MIXED = [Y, Y, TWO, arrow(*REST, o), o]


def mixed_globals(i, b, g, p):
    za, zb = globals_at(i, b, g, p)[:2]

    def y(c, d, j):
        return (c(left, I), c(right, K(b)),
                c(K(K(b)), K(d(c(left, I), b))),
                c(lam([o, o], lambda l, r: j(b, r)), K(b)))[i]

    def e(x, s, r, t, f, u, h, v):
        return (g(lam([o], lambda z: x(s(r(f(u(h(v(z), b)), b), b)), b))),
                g(lam([o], lambda z: x(b, r(b, t(f(b, h(b, z))))))),
                s(t(u(f(v(h(p, b)), b)))),
                s(t(f(b, h(b, p)))))[i]
    return za, zb, lam([C, P, P], y), lam(REST, e), b


def mixed_term(mode):
    def body(A, B, y, e, b):
        def plain(x, s, r, t):
            return y(lam([P, S], lambda f, u:
                     y(lam([P, S], lambda h, v:
                       e(x, s, r, t, f, u, h, v)), f, f)), x, r)

        E = A(lam([P, S], lambda x, s:
              B(lam([P, S], lambda r, t: plain(x, s, r, t)))))
        if mode == "raw":
            return E

        # Use the first two source calls themselves as the initial blocks.
        def start(x, s, r, t):
            def store(c, a):
                def step(n, older, args):
                    if n == 2:
                        return e(*args)

                    def outer(F, U):
                        def fresh(f, u):
                            def join(l, q):
                                if n == 0:
                                    if mode != "omit":
                                        l = a(l)
                                    if mode == "both":
                                        q = a(q)
                                z = F(f(s(l), E), f(E, t(q)))
                                return f(z, z)
                            new = lam([o, o], join)
                            un = lam([o], lambda z: u(U(s(z))))
                            return step(n+1, [new, new], args+[new, un])

                        return y(lam([P, S], fresh), *older)
                    saved = {"left": x, "right": r}.get(mode, c)
                    return y(lam([P, S], outer), *([saved]*2 if n else [x, r]))

                return step(0, [x, r], [x, s, r, t])
            return y(lam([P, S], store), x, r)
        return A(lam([P, S], lambda x, s:
                 B(lam([P, S], lambda r, t: start(x, s, r, t)))))
    return lam(MIXED, body)


def mixed():
    assert [order(t) for t in MIXED] == [4, 4, 4, 3, 1]
    cases = dict(raw=(), good=(), omit=(2,), both=(1, 3), left=(3,), right=(2,))
    for mode, misses in cases.items():
        body = mixed_term(mode)
        assert order(body.ty) == 5
        for i in range(4):
            row = read(lambda *xs: body(*mixed_globals(i, *xs)), int(i >= 2))
            check_row(row, i not in misses)
    print(4 * len(cases), "typed tests with disjoint then common tags")


def named():
    widths = (2, 1)
    ps = list(paths(widths))
    f, v = (0, L), (1, L)

    def clears(p, first_u, d, z):
        t = branch(p, z, widths, D)
        if first_u:
            return value(t, (D, value(t, (L, L))))
        gate = bapply(d, L, D)
        return value(t, (gate, gate))

    # With d=D only the empty path is available in the second input.
    for first_u, d in product((True, False), range(4)):
        actual = {p for p in ps if clears(p, first_u, d, H)
                  and not clears(p, first_u, d, D)}
        expected = {(), (v,), (v, f)} if first_u else (
            {(), (v,), (f,), (f, v), (v, f)} if d == L else {()})
        assert actual == expected, (first_u, d, actual)
    for p in ps:
        if clears(p, True, D, H):
            assert thin(p, 2)[0][0] == D
        if clears(p, False, D, H):
            assert p == ()
    # A late tag at u, with f alone never needing d.
    for d in (D, L):
        for p in ((f,), (f, v)):
            t = branch(p, H, widths, D)
            assert value(t, (L, d)) == (H if d == L or len(p) == 1 else D)
    print(8 * len(ps), "named probes, 4 late-tag checks")


def relation():
    # Nonzero ground values are two different names.
    def rel(x):
        return 0 in x or x[0] == x[1]
    ts = [t for t in product(range(3), repeat=3) if rel(t)]
    assert all((l[0], l[1], 0) in ts for l in ts)
    # Binary slot maps an input to itself, the other input,
    # constant b or the inside hit.
    def out(ds, l, r):
        return tuple(bapply(d, a, b) for d, a, b in zip(ds, l, r))
    count = 0
    for ds in product((D, L, R), (D, L, R), range(4)):
        valid = all(rel(out(ds, l, r)) for l, r in product(ts, repeat=2))
        assert not (valid and ds[:2] == (L, R) and ds[2] != D)
        if not valid:
            continue
        for l, r in product(ts, repeat=2):
            assert rel(out(ds, l, (r[0], r[1], 0)))
            count += 1
    print(count, "triple checks for the changed sibling")


def local():
    # P_A,U_A and P_B,U_B. The two tests use opposite arms.
    init = {a: thin(((1, L), (0, a)), 2) for a in (L, R)}
    stats = Counter()
    for a, x, y in product((L, R), init[L], init[R]):
        anchors = {L: x, R: y}
        other = L+R-a
        p, u = anchors[a]
        q, t = anchors[other]
        assert u in (L, H) and t in (L, H)
        assert u == H or p in (H, a)
        # The other direction is forced through a tag or a previous letter.
        if t == L:
            answer = bapply(q, L, H) if a == L else bapply(q, H, L)
            assert answer == H
            stats["conflict"] += 1

        # Two unary slots, a first branching slot, then the mixed slot.
        sizes = (1, 2, 1, 3)
        for path in paths(sizes):
            if not path or path[-1] != (3, a):
                continue
            if 1 in dict(path) and dict(path)[1] != a:
                continue
            paid = path if u == L else ()
            for n in range(len(path)+1):
                r = path[:n]
                for last in [None]+[i for i in range(4) if i not in dict(r)]:
                    end = H if last is None else node(last, *([D]*sizes[last]))
                    actual = branch(r, end, sizes, D)
                    for h, F, C0 in product(path_tests(r, last, sizes),
                                            thin(path, 4), thin(paid, 4)):
                        def slot(i):
                            s = m(h[i], F[i])
                            if s < L:
                                return s
                            if i == 0:       # full unary
                                return s
                            if s > R:
                                return H
                            if u == H:       # restricted unary or selected arm
                                return H
                            if i == 3:
                                for j, _ in path[:-1]:
                                    if C0[j] < L:
                                        return C0[j]
                            return s

                        z = tuple(slot(i) for i in range(4))
                        assert value(actual, z) == H
                        if len(r) == len(path) and all(z[i] == j for i, j in r):
                            assert u == L and all(C0[i] == j for i, j in r[:-1])
                            assert C0[3] in (a, H)
                            stats["domain"] += 1
                        stats["tests"] += 1
    print("mixed choices", dict(stats))


if __name__ == "__main__":
    samples()
    mixed()
    named()
    relation()
    local()
