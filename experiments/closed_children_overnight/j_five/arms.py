"""Replacing a binary callback by unary callbacks at J. Python 3.9+.
Run python3 -B arms.py. See arms.md for the formulas and proof obligation.
"""
from collections import Counter

from catalogue import BEFORE, INSIDE, catalogue, failures, print_supply
from replay import G, I, K, S, arrow, lam, o, order
from rows import C, P, PAIRS, Y, at, callback, left, read, right, shift
from support import check_row


def direction(y, after_h=False):
    """Projection on two ground holes in the dark probe, 0 for miss."""
    def reads(f, h, j):
        v = f in (1, j)
        return (h == 1 or (h == 2 and v)) if after_h else v
    choices = [j for j in (2, 3) if y[sum(at(f, h) for f, h in PAIRS if reads(f, h, j))]]
    assert len(choices) <= 1
    return choices[0] if choices else 0


def run(a, y, j, c, inside):
    """Compute E by table lookup. Each inside read of a before c uses its shift."""
    def unary(v, x):
        return x if v == 2 else v

    def invoke(body, lower):
        part = sum(at(f, h) for f, h in PAIRS if body(f, h, lower))
        if lower:
            return y[part]
        other = sum(at(f, h, 1) for f, h in PAIRS if body(f, h, True))
        return a[part | other]

    def outer(F, H, lower):
        if F < 2:
            return F

        def inner(f, h, down):
            # Inside a shifted inner query the old before H shifts too.
            old = shift(H) if down and not lower else H
            if f >= 2 and f != F:
                if j == 0:
                    f = 0
                elif F == j:
                    f = unary(old, unary(h, 0))
                else:
                    f = unary(h, unary(old, 0))
            return bool(c & at(f, h, int(down and not inside)))
        return invoke(inner, lower)
    return invoke(outer, inside)


def arms(y, b, c):
    """The three fresh order-four heads followed by the implementation of E."""
    D = arrow(S, S, o)

    def outer(u, v):
        return y(lam([P, S], lambda F, H: F(u(H), v(H))))

    def d(i):
        def bind(H, m):
            def inner(f, h):
                u, v = H(h(b)), h(H(b))
                w = y(lam([P, S], lambda a, s: a(u, v) if i == 0 else a(v, u)))
                return m(lam([o], lambda z: f(z, w) if i == 0 else f(w, z)), h)
            return y(lam([P, S], inner))
        return lam([S, D], bind)

    def child(i):
        m = lam([S, S], lambda v, h: c(lam([o, o], lambda x, z: v((x, z)[i])), h))
        return lam([S], lambda H: d(i)(H, m))

    outer_head = lam([G, G], outer)
    assert order(outer_head.ty) == order(arrow(S, D, o)) == 4 and y.ty == Y and c.ty == C
    return outer_head(child(0), child(1))


def typed(code, u, inside, yes):
    def test(b, g, p):
        return arms(print_supply(code, b), b, callback(u, b, g, p))
    check_row(read(test, int(inside)), yes)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    counts = Counter()
    directions = Counter()
    tests = Counter()
    for a, y, code in catalogue():
        j = direction(y)
        k = direction(y, True)
        forced = bool(failures(a))
        ok = True
        for inside, (data, cbs) in enumerate(((a, BEFORE), (y, INSIDE))):
            for c, u in cbs.items():
                if data[c]:
                    hit = run(a, y, j, c, inside)
                    typed(code, u, inside, bool(hit))
                    tests[inside, bool(hit)] += 1
                    ok &= bool(hit)
        counts[forced, ok] += 1
        directions[j, k, ok] += 1
    print('positive inputs by (level, new bit)', sorted(tests.items()))
    print('by (first, after h, passes)', sorted(directions.items()))
    print('by (forced, passes)', sorted(counts.items()))
    assert tests == {(0, False): 218, (0, True): 3962, (1, False): 109, (1, True): 2820}
    assert counts == {(True, True): 140, (True, False): 30,
                      (False, True): 68, (False, False): 47}
    for j in (2, 3):
        assert directions[j, j, True] == 49 and directions[j, 0, True] == 40
        assert directions[j, 5-j, True] == 15 and directions[j, 5-j, False] == 33
    assert sum(n for (j, k, ok), n in directions.items() if not j and not ok) == 11

    for example in (0, 1):
        def body(b, g, p, changed):
            y = lam([C], lambda c: c(left, K(c(right, I if example else K(b)))))
            if example:
                c = lam([P, S], lambda f, h: h(g(lam([o], lambda x: f(b, x)))))
            else:
                c = lam([P, S], lambda f, h: f(h(b), g(I)))
            return arms(y, b, c) if changed else y(c)
        for changed in (False, True):
            check_row(read(lambda *v: body(*v, changed), 0), not (example and changed))
    print("PASS: 7109 positive inputs, 208 of 285 tables, two typed examples")


if __name__ == '__main__':
    main()
