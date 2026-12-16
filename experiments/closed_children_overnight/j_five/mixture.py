"""One bound using different tests at different inputs. Run python3 -B mixture.py."""
from collections import Counter
from functools import lru_cache
from itertools import product

from aligned import high, unary
from catalogue import (BEFORE, INSIDE, QUIET, catalogue, conflict, failures, moves,
                       probe, typed)
from merge import m
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, PAIRS, Y, at, callback, left, read, right, subset
from support import check_row, exact


def combine(a, b, mode):
    (f, h), (r, s) = a, b
    return m(f, r), (m(h, s), m(s, h), s)[mode]


def combine_terms(f, h, r, s, answer, mode):
    # Only the two unary probes and s are needed as fresh names in the body.
    first = lam([o], lambda x: r(x, answer))
    second = lam([o], lambda x: r(answer, x))
    x = lam([o, o], lambda a, b: f(first(a), second(b)))
    v = lam([o], lambda z: (h(s(z)), s(h(z)), s(z))[mode])
    return x, v


def table_controls():
    count = 0
    for mode, a, b in product(range(3), PAIRS, PAIRS):
        for i, j in product(range(2), repeat=2):
            def body(z, g, p):
                u, v = high(a[0], z, p), unary(a[1], z, p)
                r, s = high(b[0], z, p), unary(b[1], z, p)
                x, h = combine_terms(u, v, r, s, p, mode)
                return x([z, p][i], [z, p][j]), h([z, p][i])
            f, h = combine(a, b, mode)
            expected = [f if f < 2 else (i, j)[f-2], h if h < 2 else i]
            for k, ok in enumerate(expected):
                check_row(read(lambda *args: body(*args)[k], 1), bool(ok))
                count += 1
    for a in QUIET:
        assert combine(a, a, 1) == a
        # Also test two copies at the before level, restoring a live answer.
        for i, j in product(range(2), repeat=2):
            def body(z, g, p):
                u, v = high(a[0], z, p), unary(a[1], z, p)
                x, h = combine_terms(u, v, u, v, g(I), 1)
                w = [z, g(I)]
                return x(w[i], w[j]), h(w[i])
            for k, ok in enumerate([(0, 0, i, j)[a[0]], (0, 0, i)[a[1]]]):
                check_row(read(lambda *args: body(*args)[k], 0), bool(ok))
                count += 1
    print("typed slot and diagonal controls", count)


def wins(y):
    return frozenset(t for t in y if y[t])


def suff(win, q):
    return all(t in win or not subset(q, t) for t in INSIDE)


@lru_cache(None)
def ready(win, mode):
    """Saved alpha allowed with any later successful inside callback."""
    out = 0
    for a in PAIRS:
        ok = True
        for t in win:
            q = sum(at(*b) for b in PAIRS
                    if (t & at(*b)) and (t & at(*combine(a, b, mode))))
            if not suff(win, q):
                ok = False
                break
        if ok:
            out |= at(*a)
    return out


def test(before, inside, mode):
    aw, iw = wins(before), wins(inside)
    z = ready(iw, mode)
    return (all(suff(iw, z & t) for t in iw)
            and all(any(all(z & at(*a) for a in (d,) + s) for d, s in moves(aw, t))
                    for t in aw))


def path(before, inside):
    # Compare the four inside probes with the before condition independently.
    ok = all(inside[probe(j, True, 1)] == inside[probe(j, False, 1)] for j in (2, 3))
    assert ok == (not failures(before))
    return ok


def readings(build):
    def one(tables, level):
        out = {}
        for t, rep in tables.items():
            def body(b, g, p):
                return build(b)(callback(rep, b, g, p))
            row = read(body, level)
            ok = exact(row)
            check_row(row, ok)
            out[t] = int(ok)
        return out
    return one(BEFORE, 0), one(INSIDE, 1)


def classify():
    added = []
    kinds = Counter()
    passed = Counter()
    for a, y, code in catalogue():
        p = path(a, y)
        flags = tuple(test(a, y, mode) for mode in range(3))
        kinds[p, flags[1]] += 1
        passed[flags] += 1
        if not p and flags[1]:
            added.append((a, y))
            typed(code, a, y)
            assert any(all(conflict(*op) for op in moves(wins(a), t)) for t in wins(a))
    assert kinds == {(True, False): 109, (True, True): 6, (False, True): 4,
                     (False, False): 166}
    for l, r in ((left, right), (right, left)):
        for extra in (False, True):
            def build(b):
                z = K(b)
                def head(c):
                    arm = c(K(K(c(r, I))), z) if extra else c(r, z)
                    return c(l, K(arm))
                return lam([C], head)
            entry = readings(build)
            assert entry in added
            added.remove(entry)
    assert not added
    a, y = readings(lambda b: supply(0, b))
    assert ready(wins(y), 1) == sum(at(f, h) for f, h in PAIRS if f)
    assert test(a, y, 1) and not path(a, y)
    a, y = readings(lambda b: supply(2, b))
    assert path(a, y) and not test(a, y, 1)
    print("path, unrestricted rows", dict(kinds))
    print("old first, fresh first, fresh alone", dict(passed))


# A fresh left/right choice for the first branch. The other supply starts at h.
T = arrow(P, S, P, S, o)


def supply(i, b):
    if i == 2:
        return lam([C], lambda c: c(K(K(b)), K(c(left, I))))
    return lam([C], lambda c: c(left, K(c(right, K(b)))))


def argument(i, b, g, p):
    def body(f, h, r, s):
        t = p if i == 3 else g(I)
        if i == 0:
            return r(s(b), f(h(b), t))
        if i == 1:
            return r(f(t, b), b)
        if i == 2:
            return s(r(h(f(t, b)), b))
        return r(s(b), f(t, b))
    return lam([P, S, P, S], body)


def formula(mode):
    def ground(y, e):
        def first(f, h):
            def second(r, s):
                if mode == 3:
                    return e(f, h, r, s)
                x, u = combine_terms(f, h, r, s, e(f, h, r, s), mode)
                return e(f, h, x, u)
            return y(lam([P, S], second))
        return y(lam([P, S], first))
    return lam([Y, T], ground)


def example():
    assert [order(t) for t in (P, S, T, C, Y, J.ty)] == [2, 2, 3, 3, 4, 4]
    expected = [(True, True, True, False), (True,)*4, (True, True, False, True), (True,)*4]
    for mode in range(4):
        term = formula(mode)
        assert order(term.ty) == 5
        rows = [read(lambda b, g, p: term(supply(i, b), argument(i, b, g, p)),
                     int(i == 3)) for i in range(4)]
        for row, ok in zip(rows, expected[mode]):
            check_row(row, ok)
        packed = pack(rows)
        assert (normal(packed) == normal(J)) == all(expected[mode])
        assert tuple(map(exact, rows)) == expected[mode]
    print("two calls, original and three variants", expected)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    table_controls()
    classify()
    example()
