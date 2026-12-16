"""Inside and before tests for samples.md. Run python3 -B samples.py."""
from collections import Counter
from itertools import product

from anchor import under_g
from arms import direction
from catalogue import BEFORE, INSIDE, QUIET, catalogue, failures, print_supply
from mixture import suff, wins
from replay import G, I, J, K, S, arrow, lam, o, order
from rows import C, P, PAIRS, Y, at, callback, left, read, right
from support import check_row


def columns(level, t):
    """Each row is D=0, hit=1, projection to z=2 or w=3."""
    out = []
    for f, h in QUIET:
        if t & at(f, h):
            out.append(1)
            continue
        # A before projection is recognized on the inside shift.
        z = f == 0 and bool(t & at(1, h, 1-level))
        w = h == 0 and bool(t & at(f, 1, 1-level))
        assert not (z and w)
        out.append(2 if z else 3 if w else 0)
    return tuple(out)


def sample(c, j, z, w):
    f, h = QUIET[j]
    return c([K(K(z)), None, left, right][f], I if h else K(w))


def typed_columns():
    n = 0
    for level, terms in enumerate((BEFORE, INSIDE)):
        for t, u in terms.items():
            for j, result in enumerate(columns(level, t)):
                for l, r in product(range(2), repeat=2):
                    def test(b, g, p):
                        use = (b, p if level else g(I))
                        return sample(callback(u, b, g, p), j, use[l], use[r])
                    check_row(read(test, level), bool((0, 1, l, r)[result]))
                    n += 1
    print("typed samples", n)


def solve(rows):
    """No query can split different positive tests on the same dark input."""
    if not rows:
        return ()
    for j in range(len(QUIET)):
        entries = {r[j] for r in rows}
        if 0 in entries or len(entries) == 1 and 1 not in entries:
            continue
        children = tuple(solve({r for r in rows if r[j] == k}) for k in (2, 3))
        if None in children:
            return None
        return (j, *children)
    return None


def run(tree, c, b):
    if not tree:
        return b
    j, u, v = tree
    return sample(c, j, run(u, c, b), run(v, c, b))


def closed(t):
    """Query f and then h on both arms. The right side uses literal projections."""
    return sum(at(f, h) for f, h in PAIRS
               if f == 1 or (f and (h == 1 or h == 2 and t & at(f, 2))))


def closure_term(c):
    return lam([P, S], lambda f, h: f(h(c(left, I)), h(c(right, I))))


def compare():
    stat = Counter()
    total = changed = 0
    nd = sum(at(f, h) for f, h in PAIRS if f and h)
    for a, y, code in catalogue():
        iw = wins(y)
        nond = all(suff(iw, t & nd) for t in iw)
        ok = all(y[closed(t)] for t in iw)
        allbefore = all(a[closed(t) | closed(t >> len(PAIRS)) << len(PAIRS)]
                        for t in wins(a))
        assert (not nond or ok) and (not ok or allbefore)
        table = {(l, t) for l, row in enumerate((a, y)) for t in wins(row)}
        rows = {columns(l, t) for l, t in table}
        tree = solve(rows)
        assert solve({columns(1, t) for t in iw}) is not None
        if ok:
            assert tree is not None
        q, r = direction(y), direction(y, True)
        anchored = (not r or bool(q)) and all(not a[under_g(j, True)] or q == j for j in (2, 3))
        stat["nonmiss"] += nond
        stat["closure"] += ok
        stat["samples"] += tree is not None
        stat["samples outside anchor"] += tree is not None and not anchored
        stat["samples failing path"] += tree is not None and bool(failures(a))
        for l, t in table:
            u = (BEFORE, INSIDE)[l][t]

            def trial(b, g, p):
                c = callback(u, b, g, p)
                return print_supply(code, b)(closure_term(c))
            predicted = (a, y)[l][closed(t) if l else
                                    closed(t) | closed(t >> len(PAIRS)) << len(PAIRS)]
            check_row(read(trial, l), bool(predicted))
            total += 1
            if tree is not None:
                def edited(b, g, p):
                    return run(tree, callback(u, b, g, p), b)
                check_row(read(edited, l), True)
                changed += 1
    assert total == 7109
    assert stat == {"nonmiss": 26, "closure": 46, "samples": 225,
                    "samples outside anchor": 34, "samples failing path": 120}
    print("one binary plus one unary", dict(stat), "typed closure / edited", total, changed)


def obstruction():
    assert QUIET == ((0, 0), (0, 2), (2, 0), (2, 2), (3, 0), (3, 2))
    table = ((0, 0, 1, 1, 0, 0), (2, 2, 0, 1, 3, 0), (2, 2, 3, 0, 1, 1))
    assert solve(set(table)) is None
    for row in table:
        assert solve(set(table) - {row}) is not None
    y = lam([C], lambda c: c(left, lam([o], lambda z: c(right, K(z)))))
    for i, row in enumerate(table):
        def make(b, g):
            return (lam([P, S], lambda f, h: g(lam([o], lambda x: f(x, b)))),
                    lam([P, S], lambda f, h: f(g(h), h(b))),
                    lam([P, S], lambda f, h: f(h(b), g(I))))[i]

        check_row(read(lambda b, g, p: y(make(b, g)), 0), True)
        for j, entry in enumerate(row):
            for l, r in product(range(2), repeat=2):
                def test(b, g, p):
                    values = [b, g(I)]
                    return sample(make(b, g), j, values[l], values[r])
                check_row(read(test, 0), bool((0, 1, l, r)[entry]))
    print("minimal blocked family and full re-entry", len(table))


def ground():
    """Two callbacks, ground argument, ternary slot, binder under g and a second call."""
    ternary = arrow(o, o, o, o)
    main = arrow(P, ternary, o, o)
    side = arrow(P, o)
    full = arrow(main, side, o)
    assert [order(t) for t in (J.ty, ternary, main, side, full, arrow(full, o, o))] == [
        4, 2, 3, 3, 4, 5]
    choices = (left, right)
    tri = [lam([o]*3, lambda *xs: xs[i]) for i in range(3)]
    seen = Counter()
    for j, k, t, level, use in product(range(2), range(3), range(2), range(2), range(4)):
        def test(b, g, p, version):
            def apply(c, d):
                z = d(choices[t])
                x = c(choices[j], tri[k], z)
                return c(K(K(x)), tri[k], z)

            def on_pin(f, w, z, v):
                site = w(*(v if index == k else b for index in range(3)))
                x = f(*(site if l == j else b for l in range(2)))
                return (z, x, f(z, z), w(x, x, x))[use]

            def body(f, w, z):
                if level:
                    return on_pin(f, w, z, p)
                if use == 0 or use == 2:
                    return on_pin(f, w, z, b)
                return g(lam([o], lambda v: on_pin(f, w, z, v)))
            c = lam([P, ternary, o], body)
            v = p if level else g(I)
            d = lam([P], lambda f: f(v, b) if not t else f(b, v))
            y = lam([main, side], apply)
            assert y.ty == full
            if not version:
                return y(c, d)
            def fixed(*slots):
                c1 = lam([P, ternary, o], lambda f, w, z:
                         f(*(w(*(slots[3*i+r](z) for r in range(3))) for i in range(2))))
                d1 = lam([P], lambda f: f(slots[6], slots[7]))
                return y(c1, d1)
            op = lam([S]*6 + [o, o], fixed)
            assert order(op.ty) == 3
            exposed = [lam([o], lambda z: c(a, u, z)) for a in choices for u in tri]
            return op(*exposed, d(left), d(right))
        for version in (0, 1):
            ok = bool(version or level or use in (0, 2))
            check_row(read(lambda *xs: test(*xs, version), level), ok)
            seen[version, ok] += 1
    print("two callbacks, original/changed and result", dict(seen))
    assert seen == {(0, True): 72, (1, True): 96, (0, False): 24}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    typed_columns()
    compare()
    obstruction()
    ground()
