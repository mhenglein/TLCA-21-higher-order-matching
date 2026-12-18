"""Finite typed probes for locate_site.md. Run with python3 -B."""
from itertools import product

from choice_words import LL, paired
from first_child import LATE, LEFT, RIGHT, TYPES, Y, actual
from replay import G, I, J, K, S, arrow, lam, normal, o, order
from rows import P


def call(y, b, child, side, weak):
    return paired(y, lam(TYPES, child), lam(TYPES, side), b, LL if weak else None)


def chain(q, name):
    n = 0
    while q[0] == name:
        q, = q[1]
        n += 1
    return n, q


def cross(y, b, z, x, w, edit=None, weak=False):
    def child(f, r, u):
        def use(i, slot, rest):
            if edit is None or i not in edit[0]:
                return slot(rest, b)
            d = edit[0][i]
            return slot(d, d) if edit[1] else d
        a = lam([o], lambda v: use(1, r, v))
        c = lam([o], lambda v: use(2, r, v))
        return use(0, f, x(a(c(z)), c(a(z))))
    return call(y, b, child, lambda *_: w(b), weak)


def locate(y, b, z, x, a, c):
    def select(v):
        # Compose the two copies on ground holes. The minus copy
        # selects the first placement. Ask plus in its selected arm.
        def plus(chosen):
            return cross(y, b, z, x, K(chosen(v)), ({1: b, 2: b}, True))
        return cross(y, b, z, x, K(b), ({1: plus(a), 2: plus(c)}, False))
    return lam([o], select)


def probes():
    n = 0
    for t, weak, positive in product(range(2), (False, True), (False, True)):
        x = (LEFT, RIGHT)[t]
        for slot, domain, expected in [('f', (0,), 2), ('r', (1, 2), 5 if positive else 3+t)]:
            def body(b, z, d0, d1, d2, e):
                holes = (d0, d1, d2)
                return cross(actual(LATE, b), b, z, x, K(e),
                             ({j: holes[j] for j in domain}, positive), weak)
            result = normal(lam([o]*6, body))[1]
            assert result == (expected, ()), (t, weak, positive, slot, result)
            n += 1
    print(n, "f and r probes")


def split():
    def print_body(y, b, z, x, a, c):
        return cross(y, b, z, x, locate(y, b, z, x, a, c))
    term = lam([Y, o, o, P, S, S], print_body)
    assert order(term.ty) == 5 and order(J.ty) == 4
    for t in range(2):
        x = (LEFT, RIGHT)[t]
        def ground(b, z, a, c):
            return term(actual(LATE, b), b, z, x, a, c)
        result = normal(lam([o, o, S, S], ground))[1]
        assert result == (2+t, ((0, ()),)), (t, result)
    n = 0
    for t, ux, ua, uc in product(range(2), range(3), range(3), range(3)):
        def ground(b, p):
            vals = I, K(b), K(p)
            d = lam([o, o], lambda *vs: vals[ux](vs[t]))
            return term(actual(LATE, b), b, p, d, vals[ua], vals[uc])
        result = normal(lam([o, o], ground))[1]
        hit = ux == 2 or (ux == 0 and (ua, uc)[t] == 2)
        assert result == (int(hit), ())
        n += 1
    print("two open dispatches and", n, "inside assignments")


def inner(y, b, source, w, edit=None, weak=False):
    def child(f, r, u):
        def use(i, slot, rest):
            if edit is None or i != edit[0]:
                return slot(rest, b)
            return slot(edit[1], edit[1]) if edit[2] else edit[1]
        return use(0, f, source(lam([o], lambda v: use(1, r, v))))
    return call(y, b, child, lambda f, r, u: w(f(b, u(b))), weak)


def mixed():
    n = 0
    for weak, outside in product((False, True), repeat=2):
        def ground(b, z, g, w):
            src = lam([S], lambda k: k(z)) if outside else g
            return inner(actual(LATE, b), b, src, w, None, weak)
        def probe(b, z, d, e):
            src = lam([S], lambda k: k(z)) if outside else lam([S], lambda _: b)
            return inner(actual(LATE, b), b, src, K(e), (index, d, plus), weak)
        result = normal(lam([o, o, G, S], ground))[1]
        if not outside:
            h, (result,) = result
            assert h == 2
        assert chain(result, 3) == (6, (1 if outside else 4, ()))
        for index, plus in product(range(2), (False, True)):
            actual_reply = normal(lam([o]*4, probe))[1]
            h = 2 if index == 0 else 0 if not outside else 3 if plus else 2
            assert actual_reply == (h, ())
            n += 1
    print("four open readings inside and under g,", n, "mixed probes")


def early(y, b, src, x, w, holes=None, weak=False):
    def child(f, r, u):
        def arm(i):
            if holes is not None:
                return holes[i]
            return f(src(lam([o], lambda v: r(v, b))), b)
        return x(arm(0), arm(1))
    return call(y, b, child, lambda f, r, u: w(f(b, u(b))), weak)


def earlier():
    def print_body(y, b, src, x, a, c):
        def dispatch(v):
            return early(y, b, src, x, K(b), (a(v), c(v)))
        return early(y, b, src, x, lam([o], dispatch))
    term = lam([Y, o, G, P, S, S], print_body)
    assert order(term.ty) == 5
    n = 0
    for t, outside in product(range(2), (False, True)):
        x = (LEFT, RIGHT)[t]
        def ground(b, z, g, a, c):
            src = lam([S], lambda k: k(z)) if outside else g
            return term(actual(LATE, b), b, src, x, a, c)
        result = normal(lam([o, o, G, S, S], ground))[1]
        if not outside:
            h, (result,) = result
            assert h == 2
        assert chain(result, 3+t) == (6, (1 if outside else 5, ()))
        for weak in (False, True):
            def probe(b, z, l, r):
                src = lam([S], lambda k: k(z)) if outside else lam([S], lambda _: b)
                return early(actual(LATE, b), b, src, x, K(b), (l, r), weak)
            assert normal(lam([o]*4, probe))[1] == (2+t, ())
            n += 1
    print("four mixed dispatches and", n, "earlier probes")


if __name__ == "__main__":
    probes()
    split()
    mixed()
    earlier()
