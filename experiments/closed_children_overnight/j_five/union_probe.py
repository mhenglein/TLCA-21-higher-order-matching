"""Typed controls and finite table checks for union_probe.md. Python 3.9+."""
from collections import Counter
from itertools import product

from catalogue import BEFORE, catalogue, moves
from older import trim
from replay import G, I, K, S, arrow, lam, normal, o, order
from rows import C, P, Y, at, left, read, right
from support import check_row


def catalogue_pairs():
    # Binary f, unary r. In the case to test f must be late.
    # The only remaining early paths are empty and r.
    demands = Counter()
    for before, inside, _ in catalogue():
        win = frozenset(t for t in BEFORE if before[t])
        for t in win:
            (f, r), = {trim(t, d) for d, _ in moves(win, t)}
            if not f or t & at(1, r):
                continue
            early = bool(r and t & at(f, 1))
            # Both possible probe lengths, at each of two pin placements.
            answers = []
            for longer in (False, True):
                def masks(j):
                    return sum(at(u, v) for u, v in product(range(4), range(3))
                               if (v == 1 and longer) or
                               ((not longer or v == 2) and u in (1, j)))
                answers.append(tuple(inside[masks(j)] for j in (2, 3)))
            demands[f, bool(r), early, tuple(answers)] += 1
    hist = Counter()
    for (a, n), (b, m) in product(demands.items(), repeat=2):
        f, r, early, answers = a
        h, s, first, other = b
        if (f, h) != (2, 3):
            continue
        if (early and not s) or (first and not r):
            hist["move"] += n*m
            continue
        k = int(early or first)
        assert answers[k] == (1, 0) and other[k] == (0, 1)
        hist[early, first] += n*m
    print('late L/R pairs, late tests', dict(hist), sum(demands.values()))
    assert sum(demands.values()) == 504
    assert hist == {(True, True): 10404, "move": 29988, (True, False): 306,
                    (False, False): 22500, (False, True): 306}


EXT = arrow(P, P, S, o)
SIDE = arrow(S, o)
HEAD = arrow(EXT, SIDE, o)
X = arrow(HEAD, EXT, SIDE, o)


def outer(a, b):
    # On the right the off-arm and the second callback both carry x.
    def y(c, d):
        if a:
            return c(left, left, I)
        back = lam([o], lambda x: c(right, K(K(b)), K(d(K(x)))))
        return c(left, K(K(b)), K(c(left, right, back)))
    return lam([EXT, SIDE], y)


def actual(a, b, g):
    def c(w, f, r):
        if a:
            return w(g(lam([o], lambda x: r(f(x, b)))), b)
        return w(r(g(lam([o], lambda x: f(b, x)))), r(b))
    return lam([P, P, S], c)


def combined(b, l, r, mode):
    def call(w, f, v):
        # Also test repeated readings along each arm, including under v.
        node = f(l, r)
        if mode == 'repeats':
            node = w(f(f(l, b), f(b, r)), b)
        main = node if mode == 'shorter' else v(node)
        return w(main, b if mode == 'no-side' else v(b))
    return lam([P, P, S], call)


def two_callbacks():
    assert order(HEAD) == 4 and order(X) == 5
    body = lam([HEAD, EXT, SIDE], lambda y, c, d: y(c, d))
    assert body.ty == X
    n = 0
    for a in (True, False):
        def side(b):
            return lam([S], lambda v: v(b))

        def live(b, g, p):
            return body(outer(a, b), actual(a, b, g), side(b))
        check_row(read(live, 0), True)
        n += 1

        for mode in ('full', 'repeats', 'shorter', 'no-side', 'no-callback'):
            def query(b, l, r):
                d = side(b) if mode != 'no-callback' else lam([S], lambda v: b)
                return outer(a, b)(combined(b, l, r, mode), d)
            ok = a or mode in ('full', 'repeats')
            target = lam([o]*3, lambda b, l, r: (l if a else r) if ok else b)
            assert normal(lam([o]*3, query)) == normal(target)
            for i in (0, 1):
                def put(b, g, p):
                    return query(b, p, b) if not i else query(b, b, p)
                check_row(read(put, 1), ok and (a == (i == 0)))
                n += 1
    print("two callbacks, typed hits and misses", n)


def triple(kind, b, g):
    z = K(K(b))

    def y(c):
        if kind == 'A':
            return c(left, K(b))
        if kind == 'B':
            return c(z, K(c(right, I)))
        assert kind == 'T'
        return c(z, I)

    def e(f, r):
        if kind == 'A':
            return g(lam([o], lambda x: f(x, b)))
        if kind == 'B':
            return r(g(lam([o], lambda x: f(b, x))))
        return g(lam([o], lambda x: r(x)))

    return lam([C], y), lam([P, S], e)


def third():
    assert order(arrow(Y, C, o)) == 5
    body = lam([Y, C], lambda y, e: y(e))

    def row(b, g, p):
        y, e = triple(kind, b, g)
        if mode == 'plain':
            return body(y, e)

        def moved(f, r):
            return e(f, K(e(f, r)))

        if mode == 'move':
            return body(y, lam([P, S], moved))
        quiet = {'A': (left, K(b)), 'B': (right, I), 'T': (K(K(b)), I)}
        f, r = quiet[kind]
        v = (K(K(g(I))) if mode == 'f-H' else K(K(b))) if mode[0] == 'f' else f
        u = (K(g(I)) if mode == 'r-H' else K(b)) if mode[0] == 'r' else r
        return e(v, u)

    wanted = {'plain': 'ABT', 'move': 'AB', 'quiet': 'ABT',
              'f-H': 'T', 'f-D': 'T', 'r-H': 'AB', 'r-D': 'A'}
    for kind, mode in product('ABT', wanted):
        check_row(read(row, 0), kind in wanted[mode])
    print("third class, typed hits and misses", len(wanted)*3)


if __name__ == '__main__':
    two_callbacks()
    third()
    catalogue_pairs()
