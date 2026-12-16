"""Before directions and the dynamic path condition of duo.md. Python 3.9+."""
from collections import Counter
from itertools import product

from catalogue import BEFORE, catalogue, failures, moves, print_supply
from merge import combine
from replay import I, J, K, S, arrow, lam, normal, o, order
from rows import C, P, Y, at, callback, left, read, right, subset
from support import check_row


def classify():
    events = Counter()
    cases = Counter()
    typed = Counter()
    for a, _, code in catalogue():
        win = frozenset(t for t in a if a[t])
        bad = failures(a)
        for t in win:
            hit = moves(win, t)
            kinds = set()
            for (f, h), used in hit:
                # Replace f first by the constant miss, then by the before hit.
                direction = 0 if t & at(0, h) else f
                early = bool(direction and t & at(1, h))
                kinds.add((direction, early))
                if direction and not early:
                    # There is no branching in the pre-g part, so every
                    # shifted test may stop at the unary, leaving f missed.
                    stops = ((0, 1),) if not t & at(f, 0) and t & at(f, 1) else ()
                    low = at(f, h) | sum(at(*v, 1) for v in stops)
                    assert all(a[u] or not subset(low, u) for u in BEFORE)
                    assert all(stops and v[1] == 1 for v in used)
                    for x in stops:
                        assert t & at(*x, 1)
                    for old in [(f, h), *stops]:
                        for fresh in [(f, h), *stops]:
                            joined = combine(old, fresh)
                            assert joined == ((f, h) if old == fresh == (f, h) else (0, 1))
                            if old != (f, h) or fresh != (f, h):
                                assert t & at(*joined, 1)
                    # Two full calls. No pin from a parent at this level.
                    def trial(b, g, p):
                        y = print_supply(code, b)
                        c = callback(BEFORE[t], b, g, p)
                        def outside(F, V):
                            def inside_call(fresh, v):
                                both = lam([o, o], lambda l, r: F(fresh(l, b), fresh(b, r)))
                                return c(both, lam([o], lambda x: V(v(x))))
                            return y(lam([P, S], inside_call))
                        return y(lam([P, S], outside))
                    check_row(read(trial, 0), True)
                    typed["double"] += 1
            assert len(kinds) == 1
            d, early = kinds.pop()
            assert (t not in bad) or early
            events[d, early, t in bad] += 1
    for (u, nu), (v, nv) in product(events.items(), repeat=2):
        a, e, bad = u
        b, k, other = v
        if not a or not b or a == b:
            result = 'all uses agree'
        elif e or k:
            result = 'early difference'
        else:
            assert not bad and not other
            result = 'save'
        cases[result] += nu * nv
    print("applications by direction, early and forced", sorted(events.items()))
    print("ordered pairs", dict(cases), "typed", dict(typed))
    assert sum(events.values()) == 4180
    assert sum(cases.values()) == 4180**2
    assert cases == {"all uses agree": 11149832, "early difference": 6195560, "save": 127008}
    assert typed["double"] == 606


def example():
    """Two before, three inside. Store once and use twice."""
    e_type = arrow(P, S, P, S, o)

    def terms(y, a, e, changed):
        if not changed:
            return y(lam([P, S], lambda f, h: y(lam([P, S], lambda k, l: e(f, h, k, l)))))

        def store(F, H):
            def fresh(c):
                def step(f, h):
                    x = lam([o, o], lambda l, r: F(f(l, a), f(a, r)))
                    return c(x, lam([o], lambda z: H(h(z))))
                return y(lam([P, S], step))
            return fresh(lambda f, h: fresh(lambda k, l: e(f, h, k, l)))
        return y(lam([P, S], store))

    terms_at = [lam([Y, o, e_type], lambda *a: terms(*a, changed)) for changed in (False, True)]
    assert terms_at[0].ty == terms_at[1].ty
    assert [order(t) for t in (C, Y, e_type, terms_at[0].ty, J.ty)] == [3, 4, 3, 5, 4]

    def trial(i, j, b, g, p):
        k = (left, right)[i % 2]
        if i < 2:
            y = lam([C], lambda c: c(K(K(b)), K(c(k, I))))
        elif i < 4:
            y = lam([C], lambda c: c(k, I))
        else:
            y = lam([C], lambda c: c(left, K(c(right, K(b)))))

        def end(F, H, f, h):
            if i == 4:
                return F(H(b), p)
            def need(x):
                return F(f(x, b), b) if not i % 2 else F(b, f(b, x))
            return H(h(g(lam([o], need)) if i < 2 else need(p)))
        return terms_at[j](y, p, lam([P, S, P, S], end))

    for i in range(5):
        rows = [read(lambda *v: trial(i, j, *v), int(i >= 2)) for j in range(2)]
        assert normal(rows[0]) == normal(rows[1])
        for row in rows:
            check_row(row, True)
    print("two before and three inside, original and expanded", 10)


def obstruction():
    """Dropping either late test or the early return loses a hit."""
    cc = arrow(P, P, o)
    yy = arrow(cc, o)
    result = lam([yy, cc], lambda y, e: y(lam([P, P], lambda f, r: e(f, r))))
    assert (order(cc), order(yy), order(result.ty)) == (3, 4, 5)

    def trial(i, choice, b, g, p):
        k = (left, right)[i]
        y = lam([cc], lambda c: c(left, K(K(c(right, k)))))
        def source(f, r):
            u = r(b, b) if choice != 'off' else b
            v = r if choice == 'keep' or choice == 'off' else (left, right)[choice]
            return f(u, g(lam([o], lambda x: v(x, b) if not i else v(b, x))))
        e = lam([P, P], source)
        return result(y, e)
    for i, variant in product(range(2), ('keep', 'off', 0, 1)):
        check_row(read(lambda *v: trial(i, variant, *v), 0), variant in ('keep', i))
    print("two-slot control", 8)


if __name__ == "__main__":
    classify()
    example()
    obstruction()
