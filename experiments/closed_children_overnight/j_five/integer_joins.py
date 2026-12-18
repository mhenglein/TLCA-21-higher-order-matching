"""Small checks of integer_joins.md. Uses the local typed normalizer."""
from itertools import product

from first_child import LATE, Y, actual
from locate_site import call, chain
from replay import G, K, S, arrow, lam, normal, o, order

A = arrow(S, S, o)


def term(y, a, b, w, weak=False, cut=None):
    def body(f, r, u):
        def place(s, rest):
            slot = f if s == 0 else r
            if cut is None or s not in cut[0]:
                return slot(rest, b)
            d = cut[0][s]
            return slot(d, d) if cut[1] else d
        return place(0, a(*(lam([o], lambda v: place(i, v)) for i in (1, 2))))
    return call(y, b, body, lambda f, r, u: w(f(b, u(b))), weak)


def typed():
    # The Python generator above constructs each lambda before advancing i.
    t = lam([Y, A, o, S], term)
    assert (order(Y), order(A), order(t.ty)) == (4, 3, 5)
    n = 0
    for row, weak in product(range(3), (False, True)):
        def ground(b, p, g, w):
            a = lam([S, S], lambda k, l: g(k) if row == 2 else (k, l)[row](p))
            return term(actual(LATE, b), a, b, w, weak)
        q = normal(lam([o, o, G, S], ground))[1]
        if row == 2:
            h, (q,) = q
            assert h == 2
        assert chain(q, 3) == (6, (4 if row == 2 else 1, ()))
        for plus, f in product((False, True), repeat=2):
            def probe(b, df, dr1, dr2, e):
                a = lam([S, S], lambda k, l: b if row == 2 else (k, l)[row](b))
                at = {0: df} if f else {1: dr1, 2: dr2}
                return term(actual(LATE, b), a, b, K(e), weak, (at, plus))
            result = normal(lam([o]*5, probe))[1]
            expected = 1 if f else 0 if row == 2 else 4 if plus else 2+row
            assert result == (expected, ())
            n += 1
    print("six open results and", n, "probes at a crossing with no selector")


def first(seq, order):
    for j, i in enumerate(order):
        if seq[i] is not None:
            return j, seq[i]
    return None


def sub(lower, actual):
    return actual is None or (lower is not None and lower <= actual)


def clipped(q, boundary):
    return q if q is not None and q < boundary else None


def transport():
    # Lower group, true group, cut between groups. Absence is optional.
    trials = [(p, x, c) for p, x, c in product(
        (None, 0, 2, 4), (None, 0, 2, 4), (-1, 1, 3, 5)) if sub(p, x)]
    counts = [0]*3
    for rows in product(trials, repeat=3):
        lower = tuple(clipped(p, c) for p, _, c in rows)
        actual = tuple(clipped(x, c) for _, x, c in rows)
        assert all(sub(p, x) for p, x in zip(lower, actual))
        assert {j for j, x in enumerate(actual) if x is not None} <= {
            j for j, p in enumerate(lower) if p is not None}
        for order0 in [(0, 1, 2), (2, 0, 1, 2), (1, 1, 0), (2, 1, 0)]:
            pre, real = first(lower, order0), first(actual, order0)
            assert sub(pre, real)
            counts[0] += 1
            if pre is not None and real is None:
                counts[1] += 1
            if real is not None and pre[0] < real[0]:
                counts[2] += 1
    print(*counts, "total, extra demand, earlier contributing list")


def projection():
    # A common first trigger with group [0,12). G is at its left end,
    # then m and a postgap, finally w. A stop inside w emits nothing.
    # The other track may keep everything. Left ends are even.
    keys = range(0, 12, 2)
    ends = (3, 5, 7, 9, 11, 13)
    seen = extra = mixed = 0
    for cuts in product(ends, repeat=2):
        for value in keys:
            actual = tuple(value if value < c else None for c in cuts)
            demand = tuple(0 if 0 < c else None for c in cuts)
            assert all(sub(p, x) for p, x in zip(demand, actual))
            # The payer is the same left-end variant on both tracks.
            for orders in [((0, 1), (1, 0)), ((1, 0, 1), (0, 1, 0))]:
                for order0 in orders:
                    bound = first(demand, order0)
                    assert bound == (0, 0)
                    assert sub(bound, first(actual, order0))
            extra += actual.count(None)
            mixed += actual.count(None) == 1
            seen += 1
    print(seen, "trigger choices,", extra, "extra readings,", mixed, "mixed")

    # Pulling several cuts in front of first-index scans. At a first
    # stop j the result consists of the earlier positions, including
    # all unselected old positions. Use a fresh item at an optional
    # emitting stop for the control below.
    initial = list(range(0, 12, 2))
    stops = failed = 0
    for events in product((None, *initial), repeat=4):
        word = initial[:]
        reached = []
        for stop in events:
            if stop in word:
                word = word[:word.index(stop)]
                reached.append(stop)
        if not reached:
            continue
        cuts = [x for x in (-1, 1, *ends) if all(k < x for k in word)]
        assert any(all(x < stop for stop in reached) for x in cuts)
        # If the last effective stop emitted a required new item
        # at its own position the two demands on the cut conflict.
        final = word+[reached[-1]]
        failed += not any(all(k < x for k in final) and
                          all(x < stop for stop in reached) for x in cuts)
        stops += 1
    assert failed == stops
    print(stops, "early cuts and", failed, "controls retaining a stop emission")


if __name__ == "__main__":
    typed()
    transport()
    projection()
