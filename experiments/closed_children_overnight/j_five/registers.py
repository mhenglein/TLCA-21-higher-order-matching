"""Checks for registers.md. Run python3 -B registers.py with Python 3.9+."""
from collections import Counter
from itertools import product

from anchor import under_g
from arms import direction
from catalogue import BEFORE, INSIDE, catalogue, failures, moves
from mixture import readings, suff, wins
from replay import I, J, K, S, arrow, lam, o, order
from rows import C, P, PAIRS, Y, at, left, read, right
from support import check_row


def flags(a, y):
    """Nonmiss on the binary slot of each required inside test."""
    aw, iw = wins(a), wins(y)
    live = sum(at(f, h) for f, h in PAIRS if f)
    inside = all(suff(iw, t & live) for t in iw)
    shifts = all(any(all(f for f, _ in s) for _, s in moves(aw, t)) for t in aw)
    stronger = all(any(d[0] and all(f for f, _ in s) for d, s in moves(aw, t))
                   for t in aw)
    q, r = direction(y), direction(y, True)
    anchor = (not r or bool(q)) and all(not a[under_g(j, True)] or q == j for j in (2, 3))
    return inside, shifts, stronger, not bool(failures(a)), anchor


def catalogue_check():
    results = Counter(flags(a, y) for a, y, code in catalogue())
    assert sum(results.values()) == 285
    assert not any(i and not s for i, s, _, _, _ in results)
    good = Counter({(d, p, a): n for (i, s, d, p, a), n in results.items() if i and s})
    assert good == {(False, False, True): 42, (False, True, True): 26,
                    (True, False, True): 14, (True, True, True): 12,
                    (False, False, False): 8, (True, False, False): 4}
    assert sum(good.values()) == 106
    print("G / stronger / fail path / fail anchor", sum(good.values()),
          sum(n for (d, p, a), n in good.items() if d),
          sum(n for (d, p, a), n in good.items() if not p),
          sum(n for (d, p, a), n in good.items() if not a))


def retarget(n, old, new, answer):
    def body(*xs):
        return new(*(old(*(x if k == j else answer for k in range(n)))
                     for j, x in enumerate(xs)))
    return lam([o]*n, body)


def compare(n):
    def slot(i, b, hit):
        return lam([o]*n, lambda *xs: (b, hit, *xs)[i])

    def m(f, x):
        if f < 2:
            return f
        return x if x < 2 or x == f else 1

    inside, quiet, strict, fail = 0, 0, 0, 0
    for x, f in product(range(n + 2), repeat=2):
        at = m(f, x)
        for v in product(range(2), repeat=n):
            def test(b, g, p):
                impl = retarget(n, slot(x, b, p), slot(f, b, p), p)
                return impl(*((b, p)[i] for i in v))
            real, orig = (0, 1, *v)[at], (0, 1, *v)[x]
            check_row(read(test, 1), bool(real))
            inside += 1
            if f:
                assert real >= orig
                strict += real > orig
            else:
                fail += real < orig
            if x == f and x != 1:
                # Before and on shifting. Try each constant in the other arms.
                for level, aux in product(range(2), repeat=2):
                    def before(b, g, p):
                        hit = g(I) if not level else p
                        s = slot(x, b, hit)
                        impl = retarget(n, s, s, (b, hit)[aux])
                        return impl(*((b, hit)[i] for i in v))
                    check_row(read(before, level), bool(orig))
                    quiet += 1
    assert strict and fail
    print("arity / inside / quiet / strict / loss at D", n, inside, quiet, strict, fail)


E = arrow(P, P, S, S, o)


def y0(b):
    return lam([C], lambda c: c(K(K(c(left, I))), I))


def z0(b):
    return lam([C], lambda d: d(left, K(d(right, K(b)))))


def direct(b):
    return lam([C], lambda d: d(right, K(b)))


def controls(i, b, g):
    if not i:
        return y0(b), z0(b), lam([P, P, S, S], lambda F, f, H, h:
                                 g(lam([o], lambda x: H(h(x)))))

    def control(F, f, H, h):
        def body(x):
            w = H(h(x))
            return F(f(w, b), b) if i == 1 else F(b, f(b, w))
        return g(lam([o], body))
    y = lam([C], lambda c: c((left, right)[i-1], I))
    return y, direct(b), lam([P, P, S, S], control)


def example():
    for head in (y0, z0, direct, lambda b: lam([C], lambda c: c(left, I)),
                 lambda b: lam([C], lambda c: c(right, I))):
        a, y = readings(head)
        assert set(a) == set(BEFORE) and set(y) == set(INSIDE)
        assert all(flags(a, y)[:2])
    a, _ = readings(y0)
    t = sum(at(f, h) for f, h in PAIRS if h == 2)
    assert a[t] and moves(wins(a), t) == (((0, 2), ()),)

    def core(variant, b, e, F, H, k, u, f, h):
        old, new = F, f
        if variant == 1:
            old = retarget(2, F, f, u(b))
        elif variant == 2:
            new = retarget(2, f, F, u(b))
        return k(new(u(b), b), e(old, new, H, h))

    for variant in range(3):
        def body(y, z, e, b):
            def outer(F, H):
                return z(lam([P, S], lambda k, u: y(lam([P, S], lambda f, h:
                         core(variant, b, e, F, H, k, u, f, h)))))
            return y(lam([P, S], outer))
        term = lam([Y, Y, E, o], body)
        assert [order(t) for t in (P, C, Y, E, term.ty, J.ty)] == [2, 3, 4, 3, 5, 4]
        for i in range(3):
            check_row(read(lambda b, g, p: term(*controls(i, b, g), b), 0), True)

        def selected(b, g, p):
            _, _, e = controls(0, b, g)
            # At the inside test g is erased, e gives b.
            def dark(b0, f0, v, w):
                return b
            assert e.ty == E
            return core(variant, b, lam([P, P, S, S], dark),
                        K(K(b)), I, left, K(p), left, I)
        check_row(read(selected, 1), variant != 2)
    print("all 9 complete applications hit, selected inside test lost only with old outside")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    catalogue_check()
    for n in (2, 3, 4):
        compare(n)
    example()
