"""Positive tables used in rows.md and sparse.md, with typed representatives.

C = (o -> o -> o) -> (o -> o) -> o.
Compute both quotients of C and check selected order-four applications.
No term enumeration by size, Lean dependencies or external libraries.
"""
from itertools import product
from crossing import iterative
from permutations import P, left, right
from replay import G, I, J, K, ROW, S, arrow, lam, normal, o, order

C = arrow(P, S, o)
Y = arrow(C, o)
X = arrow(Y, G, o, o)
# Coordinates of one level: 0 miss, 1 hit, 2 first, 3 second.
PAIRS = list(product(range(4), range(3)))
N = len(PAIRS)
ALL = (1 << N) - 1


def at(f, v, level=0):
    return 1 << (N*level + PAIRS.index((f, v)))


def mask(test):
    return sum(at(f, v) for f, v in PAIRS if test(f, v))


def subset(a, b):
    return a & b == a


def closure(terms, levels):
    # A representative accepts b,g,pin,f,v in that order.
    # The g-head generator handles the only use of pin before.
    copies = 1 if levels == 1 else 1 + (1 << N)
    a, l, r = (copies*mask(lambda f, v: f == i) for i in (1, 2, 3))
    b, s = (copies*mask(lambda f, v: v == i) for i in (1, 2))
    while True:
        prev = list(terms.items())
        for x, u in prev:
            if b | (s & x) not in terms:
                terms[b | (s & x)] = lambda z, g, p, f, v, u=u: v(u(z, g, p, f, v))
            for y, t in prev:
                table = a | (l & x) | (r & y)
                if table not in terms:
                    terms[table] = (lambda z, g, p, f, v, u=u, t=t:
                                    f(u(z, g, p, f, v), t(z, g, p, f, v)))
        if len(prev) == len(terms):
            return terms


def shift(i):
    return 0 if i == 1 else i


def tables():
    dark = lambda z, g, p, f, v: z
    inside = closure({0: dark, ALL: lambda z, g, p, f, v: p}, 1)
    base = {0: dark}
    # Under g the only possible hit is its own fresh variable.
    for t, u in inside.items():
        table = mask(lambda f, v: t & at(shift(f), shift(v)))
        if table not in base:
            base[table] = lambda z, g, p, f, v, u=u: g(lam([o], lambda x: u(z, g, x, f, v)))
    before = closure(base, 2)
    assert len(inside) == 24 and len(before) == 45
    return inside, before


def check_row(row, yes):
    assert row.ty == ROW.ty
    assert (normal(row) == normal(ROW)) == iterative(row) == yes


def read(body, level):
    def make(b, g):
        return body(b, g, b) if not level else g(lam([o], lambda p: body(b, g, p)))
    return lam([o, G], make)


def check_table(t, u, start):
    for level in range(start, 2):
        for f, v in PAIRS:
            def body(b, g, p):
                hit = p if level else g(I)
                fv = [K(K(b)), K(K(hit)), left, right][f]
                vv = [K(b), K(hit), I][v]
                return u(b, g, p, fv, vv)
            check_row(read(body, level), bool(t & at(f, v, level-start)))


def callback(u, b, g, p):
    return lam([P, S], lambda f, v: u(b, g, p, f, v))


def configs():
    # Models return the exact truth of the application on a before table.
    def relay(t):
        # v = lambda z. c R (K z). The two bits determine its class.
        ok, passes = bool(t & at(3, 0)), bool(t & at(3, 1, 1))
        assert not (ok and passes)
        return t & at(2, 1 if ok else 2 if passes else 0)
    yield 'relay', (lambda c, b, g: c(left, lam([o], lambda z: c(right, K(z))))), relay
    yield 'constant', (lambda c, b, g: c(left, K(c(right, I)))), (
        lambda t: t & at(2, int(bool(t & at(3, 2)))))
    yield 'outside', (lambda c, b, g: g(lam([o], lambda x: c(left, K(x))))), (
        lambda t: t & at(2, 1, 1))
    yield 'inner-g', (lambda c, b, g: c(K(K(g(lam([o], lambda x: c(right, K(x)))))), I)), (
        lambda t: t & at(int(bool(t & at(3, 1, 1))), 2))


def checks(before):
    quiet = [at(f, v) for f, v in PAIRS if 1 not in (f, v)]
    for name, expr, value in configs():
        hits = [t for t in before if value(t)]
        misses = [t for t in before if not value(t)]
        for t, u in before.items():
            term = read(lambda b, g, p: expr(callback(u, b, g, p), b, g), 0)
            check_row(term, bool(value(t)))
            if not value(t):
                continue
            # All inside hits plus no more than one quiet before probe.
            lower = t & ~ALL
            assert any(all(not subset(lower | a, other) for other in misses)
                       for a in [0] + [p for p in quiet if p & t])
        print(name, len(hits), 'hits,', len(misses), 'misses')


def worked():
    good = lambda b, g, p, f, v: f(g(v), v(b))
    more = lambda b, g, p, f, v: f(g(v), g(I))
    only = lambda b, g, p, f, v: f(b, v(b))
    # Direct formulas for the examples, checked against all typed inputs.
    bits = mask(lambda f, v: f == 1 or f == 2 and v == 2 or f == 3 and v == 1)
    after = mask(lambda f, v: f == 1 or f == 3 and v == 1)
    cases = [
        (good, bits | after << N, True),
        (more, bits | mask(lambda f, v: f == 3) | mask(lambda f, v: f == 1) << N, False),
        (only, after | after << N, False)]
    assert subset(bits, cases[1][1])
    assert cases[0][1] >> N == cases[2][1] >> N
    for u, table, ok in cases:
        check_table(table, u, 0)
        t = lam([Y, G, o], lambda y, g, b: y(callback(u, b, g, b)))
        assert t.ty == X
        relay = lam([C], lambda c: c(left, lam([o], lambda z: c(right, K(z)))))
        check_row(lam([o, G], lambda b, g: t(relay, g, b)), ok)


def boundary():
    # I^n b / I^n p inside. Test the actual two different functions using
    # g before, then several arguments after erasure.
    alt = lam([G], lambda h: h(K(h(I))))
    assert order(alt.ty) == order(J.ty) == 4
    for term, ok in [(J, True), (alt, False)]:
        check_row(lam([o, G], lambda b, g: term(g)), ok)
        for n in range(4):
            for use_pin in (False, True):
                def body(b, g, p):
                    def repeat(f):
                        y = p if use_pin else b
                        for _ in range(n):
                            y = f(y)
                        return y
                    return term(lam([S], repeat))
                check_row(read(body, 1), use_pin)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert [order(t) for t in [C, Y, X]] == [3, 4, 5]
    inside, before = tables()
    for level, data in enumerate([before, inside]):
        for t, u in data.items():
            check_table(t, u, level)
    checks(before)
    worked()
    boundary()
    print('PASS:', len(before), 'before tables,', len(inside), 'inside tables,',
          '180 applications, three witness cases and the order-four boundary')


if __name__ == '__main__':
    main()
