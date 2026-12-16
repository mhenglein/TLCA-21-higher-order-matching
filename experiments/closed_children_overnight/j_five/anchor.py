"""A maximal family for replacing one branching slot. See anchor.md.
Run python3 -B anchor.py. Uses no external packages.
"""
from collections import Counter
from itertools import product

from arms import direction, run as two_branches
from catalogue import BEFORE, INSIDE, catalogue, failures, print_supply
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, PAIRS, Y, at, callback, left, read, right
from support import check_row


def projection(n, j):
    return lam([o]*n, lambda *xs: xs[j])


def replacement(y, c, n=2, other=(S,)):
    """Formula for n-ary f. Other slots are passed unchanged."""
    assert n >= 2 and all(t in (o, S) for t in other)
    F = arrow(*([o]*(n+1)))
    slots = [F, *other]
    assert y.ty == arrow(c.ty, o) and c.ty == arrow(*slots, o)
    selector = lam([o]*n, lambda *xs: y(lam(slots, lambda f, *hs: f(*xs))))
    branch = arrow(*other, o) if other else o
    receiver = arrow(*([S]*n + list(other)), o)

    def implementation(*args):
        choices, consume = args[:-1], args[-1]

        def body(f, *hs):
            def probe(i):
                return lam([o], lambda z: f(*(z if i == j else item(*hs)
                                              for j, item in enumerate(choices))))
            return consume(*(probe(i) for i in range(n)), *hs)
        return y(lam(slots, body))

    B = lam([branch]*n + [receiver], implementation)

    def use(*args):
        vs, hs = args[:n], args[n:]
        x = lam([o]*n, lambda *xs: selector(*(v(z) for v, z in zip(vs, xs))))
        return c(x, *hs)

    def choice(i):
        return lam(other, lambda *hs: c(projection(n, i), *hs))
    assert order(selector.ty) == 2 and order(B.ty) == 4
    return B(*(choice(i) for i in range(n)), lam([S]*n + list(other), use))


def transform(q, c, inside):
    """Map an input table c to the new callback passed directly to y."""
    def hit(f, h, level):
        if not q:
            f = 0
        elif f >= 2 and f != q:
            f = int(bool(c & at(f, h, level)))
        return bool(c & at(f, h, level))
    return sum(at(f, h, k) for k in range(1 if inside else 2)
               for f, h in PAIRS if hit(f, h, k))


def under_g(j, after_h):
    """h(g(f_j)) or g(h(f_j)), with x at j."""
    return sum(at(f, h, k) for k in range(2) for f, h in PAIRS
               if (after_h and h == 1) or (not k and f == j and h == 2))


def inside_h(j):
    """h(f_j) with p at j."""
    return sum(at(f, h) for f, h in PAIRS if h == 1 or (h == 2 and f in (1, j)))


def dominates(x, y):
    return all(not ans or y[t] for t, ans in x.items())


def anchors():
    """The minimal anchors at f, at h and with both slots present."""
    def literal(i, j):
        return tuple({t: int(bool(t & at(i, j))) for t in row} for row in (BEFORE, INSIDE))
    return ({i: literal(i, 0) for i in (2, 3)}, literal(0, 2),
            {i: literal(i, 2) for i in (2, 3)})


def check_exclusion(a, y, j, q, catalogue_inside):
    """Check the specific inequalities used in the proof on each rejected table."""
    As, B, Cs = anchors()
    i = 5-j
    assert q in (0, i)
    assert y[inside_h(j)]
    assert dominates(B[1], y)
    for k in (0, 1):
        for d in (i, j):
            assert dominates(As[d][k], Cs[d][k])
            assert dominates(B[k], Cs[d][k])
    if q:
        assert a[under_g(j, True)] and dominates(As[i][1], y)
        return

    assert dominates(y, Cs[j][1])
    # Common upper z c = c pi_i (K (c pi_j I)).
    z = {t: int(bool(t & at(i, int(bool(t & at(j, 2)))))) for t in INSIDE}
    assert tuple(z.values()) in catalogue_inside
    assert dominates(As[i][1], z) and dominates(y, z)
    assert Cs[j][0][under_g(j, False)]


def classify():
    ts = list(catalogue())
    catalogue_inside = {tuple(y[t] for t in INSIDE) for a, y, code in ts}
    counts, comparisons = Counter(), Counter()
    for a, y, code in ts:
        q = direction(y)
        r = direction(y, True)
        fail = {j for j in (2, 3) if a[under_g(j, True)]}
        assert fail <= {r}
        allowed = (not r or bool(q)) and fail <= {q}
        if not allowed:
            check_exclusion(a, y, r, q, catalogue_inside)
        path_conflict = bool(failures(a))
        counts[allowed, path_conflict, bool(q)] += 1
        preserves = old = True
        for inside, (bits, cbs) in enumerate(((a, BEFORE), (y, INSIDE))):
            for c, cb in cbs.items():
                if not bits[c]:
                    continue
                ans = bits[transform(q, c, inside)]
                comparisons[inside, ans] += 1
                preserves &= bool(ans)
                old &= bool(two_branches(a, y, q, c, inside))

                def test(b, g, p):
                    return replacement(print_supply(code, b), callback(cb, b, g, p))
                check_row(read(test, inside), bool(ans))
        assert allowed == preserves and (not old or allowed)
    print('by (passes, path conflict, P defined)', sorted(counts.items()))
    print('positive inputs by (level, new bit)', sorted(comparisons.items()))
    return counts, comparisons


def sharp_three():
    def sample(i, alt=None):
        def body(b, g, p):
            y = lam([C], [
                lambda u: u(left, K(b)),
                lambda u: u(K(K(b)), I),
                lambda u: u(left, K(u(right, I)))][i])
            c = [lambda f, h: g(lam([o], lambda x: f(x, b))),
                 lambda f, h: g(h),
                 lambda f, h: h(g(lam([o], lambda x: f(b, x))))][i]
            u = lam([P, S], c)
            return alt(y, u) if alt else y(u)
        return read(body, 0)

    common = lam([Y, C], lambda y, c: y(c))
    assert order(common.ty) == 5 and order(J.ty) == 4
    full = [sample(i, common) for i in range(3)]
    assert normal(pack(full)) == normal(J)
    for i in range(3):
        check_row(full[i], True)
        check_row(sample(i, replacement), i != 2)
    for omit, term in enumerate((lambda y, c: c(right, I),
                                 lambda y, c: c(left, K(c(right, I))),
                                 lambda y, c: c(left, I))):
        for i in range(3):
            check_row(sample(i, term), omit != i)


def arities():
    count = 0
    for n, k, r in product(range(2, 7), range(3), range(2)):
        other = [S]*k + [o]*r
        F = arrow(*([o]*(n+1)))
        cb = arrow(F, *other, o)
        for i in range(n):
            def test(b, g, p, level, changed, index):
                y = lam([cb], lambda c: c(projection(n, i), *([I]*k), *([b]*r)))

                def apply(f, *hs):
                    def at_index(x):
                        z = f(*(x if j == index else b for j in range(n)))
                        for h in hs[:k]:
                            z = h(h(z))
                        return z
                    z = at_index(p) if level else g(lam([o], at_index))
                    for h in reversed(hs[:k]):
                        z = h(z)
                    return z
                c = lam([F, *other], apply)
                return replacement(y, c, n, other) if changed else y(c)
            for level, changed, j in product(range(2), (False, True), (i, (i+1) % n)):
                check_row(read(lambda *arg: test(*arg, level, changed, j), level), i == j)
                count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    groups, tests = classify()
    assert groups == {(False, False, False): 8, (False, False, True): 18,
                      (False, True, True): 30, (True, False, False): 3,
                      (True, False, True): 86, (True, True, True): 140}
    assert tests == {(0, 0): 120, (0, 1): 4060, (1, 0): 16, (1, 1): 2913}
    sharp_three()
    count = arities()
    assert count == 960
    print('PASS: 229 tables, 56 exclusions, 7109 positive pairs, three requests,',
          count, 'additional arity checks')


if __name__ == '__main__':
    main()
