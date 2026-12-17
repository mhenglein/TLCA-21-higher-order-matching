"""Reads below the surviving g. Python 3.9+, see late.md."""
from collections import Counter
from itertools import product

from arms import direction
from catalogue import BEFORE, INSIDE, catalogue, failures, moves, print_supply
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import ALL, C, N, P, PAIRS, Y, at, left, mask, read, right, shift
from sites import cuts
from support import check_row


def triples():
    """Original, cut, cut with every surviving g returning p."""
    def under(t):
        return mask(lambda f, v: t & at(shift(f), shift(v)))

    inside = cuts([(0, 0), (ALL, ALL)], 1)
    # A surviving g is a successful head even if its body has been cut.
    states = {(under(t), under(u), ALL) for t, u in inside}
    states.add((0, 0, 0))
    a, l, r = [mask(lambda f, v: f == i) for i in (1, 2, 3)]
    b, s = [mask(lambda f, v: v == i) for i in (1, 2)]

    def duplicate(bits):
        return bits | (bits << N)

    def binary(x, y):
        return tuple((duplicate(a) if i < 2 else a)
                     | (u & duplicate(l)) | (v & duplicate(r))
                     for i, (u, v) in enumerate(zip(x, y)))

    def unary(x):
        return tuple((duplicate(b) if i < 2 else b) | (u & duplicate(s))
                     for i, u in enumerate(x))
    while True:
        last = list(states)
        for x in last:
            states.add((x[0], 0, 0))
            states.add(unary(x))
            for y in last:
                states.add(binary(x, y))
        if len(last) == len(states):
            assert {t for t, _, _ in states} == {u for _, u, _ in states} == set(BEFORE)
            assert {v for _, _, v in states} == set(INSIDE)
            assert len(inside) == 105 and len(states) == 344
            assert len({(t, u) for t, u, _ in states}) == 187
            return states


def probe(j, keep):
    # j-th child g h. Other child h b or b.
    return sum(at(f, h, level) for level, (f, h) in product(range(2), PAIRS)
               if f == 1 or (f == j and h == 2 and not level)
               or (keep and f == 5-j and h == 1))


def typed_probe(code, j, keep, just_head):
    def row(b, g, p):
        y = print_supply(code, b)

        def body(f, h):
            chosen = p if just_head else g(h)
            other = h(b) if keep else b
            return f(chosen, other) if j == 2 else f(other, chosen)
        return y(lam([P, S], body))
    return read(row, int(just_head))


def classification():
    states = triples()
    applications = Counter()
    classes = Counter()
    losses = Counter()
    typed = 0
    for a, y, code in catalogue():
        aw = frozenset(t for t in a if a[t])
        bad = 0
        for t, u, v in states:
            if t not in aw:
                continue
            for d, _ in moves(aw, t):
                row = (bool(a[u]), bool(y[v]), bool(u & at(*d)), bool(v & at(*d)))
                applications[row] += 1
                if row[:2] == (False, True) and row[2:] != (False, True):
                    bad += 1
        losses[bad] += 1
        index = direction(y)
        short = bool(index and a[probe(index, True)] and not a[probe(index, False)])
        assert short == bool(bad)
        missing = not index and bool(direction(y, True))
        classes[bool(failures(a)), short, missing] += 1
        for j, keep, just_head in product((2, 3), (False, True), (False, True)):
            if just_head:
                t = sum(at(f, h) for f, h in PAIRS if f in (1, j)
                        or (keep and f == 5-j and h == 1))
                expected = y[t]
            else:
                expected = a[probe(j, keep)]
            check_row(typed_probe(code, j, keep, just_head), bool(expected))
            typed += 1
    assert sum(applications.values()) == 73625
    assert applications[False, True, False, True] == 20326
    assert applications[False, True, True, True] == 80
    assert losses == {0: 251, 2: 28, 4: 6}
    assert classes == {(False, False, False): 107, (False, False, True): 8,
                       (True, False, False): 136, (True, True, False): 34}
    assert typed == 2280
    print('closure', len(states), 'move comparisons', dict(applications))
    print('defects per supply', dict(losses), 'joint classes', dict(classes))
    print('typed probes', typed)


def examples():
    # Indices 0,1 have opposite bare projections, 2 only needs h.
    # Index 3 reaches f through h only, 4,5 change f early.
    D = arrow(P, S, o, o)
    plain = lam([Y, C], lambda y, e: y(e))
    staged = lam([Y, D, C], lambda y, d, e: y(lam(
        [P, S], lambda f, h: d(f, h, e(f, h)))))
    assert [order(t) for t in (P, S, C, D, Y, J.ty, plain.ty, staged.ty)] == [
        2, 2, 3, 3, 4, 4, 5, 5]

    def run(b, g, j, use_staged):
        z, d = K(b), K(K(b))

        def yy(c):
            if j in (0, 1):
                return c((left, right)[j], z)
            if j == 2:
                return c(d, I)
            if j == 3:
                return c(d, K(c(right, I)))
            if j == 4:
                return c(left, K(c(right, z)))
            return c(right, K(c(left, z)))

        def bridge(f, h, w):
            if j == 3:
                return h(w)
            if j == 4:
                return f(h(b), w)
            if j == 5:
                return f(w, h(b))
            return w

        def source(f, h):
            if j == 0:
                return g(lam([o], lambda x: f(x, b)))
            if j in (1, 3):
                return g(lam([o], lambda x: f(b, x)))
            if j == 2:
                return g(h)
            return g(I)
        y = lam([C], yy)
        if use_staged:
            return staged(y, lam([P, S, o], bridge), lam([P, S], source))
        e = lam([P, S], lambda f, h: bridge(f, h, source(f, h)))
        return plain(y, e)

    for staged_flag, n in [(False, 5), (True, 6)]:
        tests = [read(lambda b, g, p: run(b, g, j, staged_flag), 0) for j in range(n)]
        for test in tests:
            check_row(test, True)
        assert normal(pack(tests)) == normal(J)

    # Late loss and early loss at the two concrete supplies.
    def branch(b, g, late, cut):
        z = K(b)

        def yy(c):
            if late:
                return c(left, lam([o], lambda x: c(right, K(x))))
            return c(left, K(c(right, z)))

        def argument(f, h):
            side = b if cut else h(b)
            return f(g(h), side) if late else f(side, g(I))
        return yy(lam([P, S], argument))

    k = 0
    for late, cut, head in product((False, True), repeat=3):
        term = read(lambda b, g, p: branch(
            b, lam([S], lambda _: p) if head else g, late, cut), int(head))
        check_row(term, not cut or (late and head))
        k += 1
    print('two applications', 11, 'rows, 2 products, early and late cuts', k)


def repeated(n, who, omit=-1, arm=-1):
    """One site on each of n incomparable arms. Section 6."""
    def run(b, g, p):
        s = lam([C], lambda c: c(right if who == 1 else left, K(b)))
        y = lam([C], lambda c: c(left, K(c(right, K(b)))))
        r = lam([S], lambda d: d(b) if who == 2 else g(d))
        v = K(g(I)) if who == 2 else I

        def program(s0, y0, r0, v0, zero):
            def below(ws, x, i):
                if i == n:
                    return v0(x)

                def body(f, h):
                    def selected(j):
                        return zero if (i == omit and j == arm) else h(zero)
                    return f(ws[i](selected(0), selected(1)), below(ws, x, i+1))
                return y0(lam([P, S], body))

            def bind(ws):
                if len(ws) == n:
                    return r0(lam([o], lambda x: below(ws, x, 0)))
                return s0(lam([P, S], lambda w, u: bind(ws+(w,))))
            return bind(())

        witness = lam([Y, Y, arrow(S, o), S, o], program)
        assert order(witness.ty) == 5
        return witness(s, y, r, v, b)
    return read(run, 0)


def many():
    count = 0
    for n in range(1, 6):
        ok = [repeated(n, who) for who in range(3)]
        for row in ok:
            check_row(row, True)
            count += 1
        assert normal(pack(ok)) == normal(J)
        for who, i, arm in product(range(3), range(n), range(2)):
            check_row(repeated(n, who, i, arm), int(who == 1) != arm)
            count += 1
    assert count == 105
    print('incomparable arms and deletions', count, 'rows, 5 products')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    classification()
    examples()
    many()
