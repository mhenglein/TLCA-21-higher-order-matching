"""Which slot must work below a leading g? See bare.md. Python 3.9+."""
from collections import Counter
from itertools import product

from catalogue import BEFORE, INSIDE, catalogue, moves, print_supply
from ray import node
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, Y, at, callback, left, read, right
from support import check_row
from twoslots import evaluate, profiles, trees


def basic(n):
    return arrow(*([o]*(n+1)))


def proj(n, i):
    return lam([o]*n, lambda *xs: xs[i])


def const(n, z):
    return lam([o]*n, lambda *xs: z)


def oriented(y, c, s, t, cut=None):
    """f has arity s. The leading g need not use f. r has arity t.
    With cut=('D', erased, b) keep only the g's in D.
    The analogous 'rest' choice replaces just D by b.
    cut is None for the actual implementation.
    """
    fty, rty = basic(s), basic(t)
    slots = [fty, rty]
    assert c.ty == arrow(*slots, o) and y.ty == arrow(c.ty, o)

    def q_body(*xs):
        return y(lam(slots, lambda f, r: r(*([f(*xs)]*t))))
    big_q = lam([o]*s, q_body)
    big_p = lam([o]*t, lambda *zs: y(lam(slots, lambda f, r: r(*zs))))
    assert order(big_p.ty) == order(big_q.ty) == 2

    def implementation(d, e, *extra):
        choices, main = extra[:-1], extra[-1]

        def body(f, r):
            u = lam([o], lambda w: e(d, f(*([w]*s))))

            def test(i):
                return lam([o], lambda z: r(*(z if i == j else choice(u)
                                               for j, choice in enumerate(choices))))
            return main(u, *(test(i) for i in range(t)))
        return y(lam(slots, body))

    args = [o, P] + [arrow(S, o)]*t + [arrow(*([S]*(1+t)), o)]
    head = lam(args, implementation)
    assert order(head.ty) == 4
    rest = c if cut is None or cut[0] != 'D' else cut[1]
    d = y(c) if cut is None or cut[0] != 'rest' else cut[2]

    def xx(u):
        return lam([o]*s, lambda *xs: u(big_q(*xs)))

    def choose(i):
        return lam([S], lambda u: rest(xx(u), proj(t, i)))

    def main(u, *vs):
        def rr(*zs):
            return big_p(*(v(z) for v, z in zip(vs, zs)))
        return rest(xx(u), lam([o]*t, rr))
    e = lam([o, o], lambda x, z: rest(const(s, x), const(t, z)))
    return head(d, e, *(choose(i) for i in range(t)), lam([S]*(1+t), main))


def swap(y, c):
    """Change the roles at the binary/unary type."""
    rev = arrow(S, P, o)
    yy = lam([rev], lambda a: y(lam([P, S], lambda f, r: a(r, f))))
    cc = lam([S, P], lambda r, f: c(f, r))
    return yy, cc


def signs(a, t):
    result = set()
    for d, _ in moves(a, t):
        used = tuple(not t & at(*(d[:i]+(0,)+d[i+1:])) for i in (0, 1))
        first = tuple(bool(t & at(*(d[:i]+(1,)+d[i+1:]))) and used[i] for i in (0, 1))
        root = (0 if t & at(1, 0, 1) else 1 if t & at(0, 1, 1) else None)
        assert (root is None) == (not any(first))
        result.add((root, used, first))
    assert len(result) == 1
    return result.pop()


def check_tables():
    cases = Counter()
    totals = Counter()
    for a, y, code in catalogue():
        aw = frozenset(t for t in a if a[t])
        kind = set()
        for t in sorted(aw):
            root, used, _ = signs(aw, t)
            for side in (0, 1):
                blocked = root is None and used[side]
                if blocked:
                    kind.add(side)
                def test(b, g, p):
                    yy = print_supply(code, b)
                    cc = callback(BEFORE[t], b, g, p)
                    erased = callback(BEFORE[t], b, lam([S], lambda _: b), p)
                    if side:
                        erased = swap(yy, erased)[1]
                        yy, cc = swap(yy, cc)
                    cut = ('D' if root == side else 'rest', erased, b)
                    return oriented(yy, cc, 2-side, 1+side, cut)
                check_row(read(test, 0), not blocked)
                cases[side, 'lost' if blocked else 'D' if root == side else 'rest'] += 1

        assert kind == {j for j in (0, 1) if code[0][j]}
        totals[tuple(sorted(kind))] += 1
        for t in INSIDE:
            if not y[t]:
                continue
            for side in (0, 1):
                def test(b, g, p):
                    yy = print_supply(code, b)
                    cc = callback(INSIDE[t], b, g, p)
                    if side:
                        yy, cc = swap(yy, cc)
                    return oriented(yy, cc, 2-side, 1+side)
                check_row(read(test, 1), True)
                cases[side, 'inside'] += 1
    print('typed before and inside', dict(cases))
    print('tables by possibly required slots', dict(totals))


def inside_words():
    # r first. Q copies the f arguments to every arm. At a
    # projection of f, the new leaf is the outcome of Q.
    for s, t in ((1, 2), (2, 1), (2, 2), (2, 3), (3, 2)):
        cases = Counter()
        for w, end in profiles(t, s):
            def change(tree):
                if tree in (0, 1):
                    return tree
                i, branches = tree
                z = end if end in (0, 1) else branches[end[1]-2]
                return node(i, *([z]*s))

            for c in trees(1, t, s):
                new = node(1, *(change(v) for v in c[1]))
                old = evaluate(c, (w, end))
                hit = evaluate(new, (w, end))
                assert not old or hit, (w, end, c)
                cases[old, hit] += 1
        print('word tests', s, t, sum(cases.values()), dict(cases))


def example():
    # Original f is binary. Use the unary slot as f of the proof.
    def query(y, c):
        return oriented(*swap(y, c), 1, 2)

    def supplies(i, b, g):
        yy = [lambda c: c(left, K(b)),
              lambda c: c(K(K(b)), K(c(right, I))),
              lambda c: c(left, K(c(right, K(b)))),
              lambda c: c(left, K(c(right, I)))]
        cc = [lambda f, h: g(lam([o], lambda x: f(x, b))),
              lambda f, h: h(g(lam([o], lambda x: f(b, x)))),
              lambda f, h: f(h(b), g(I)),
              lambda f, h: f(h(b), g(lam([o], lambda x: h(x))))]
        return lam([C], yy[i]), lam([P, S], cc[i])

    terms = [lam([Y, C], y) for y in (lambda y, c: y(c), query)]
    assert [order(u.ty) for u in terms] == [5, 5]
    count = 0
    for term in terms:
        rows = [read(lambda b, g, p: term(*supplies(i, b, g)), 0) for i in range(4)]
        for row in rows:
            check_row(row, True)
            count += 1
        assert normal(pack(rows)) == normal(J)
    print('four inputs at J', count, 'rows and', len(terms), 'products')


def obstruction():
    # Both leading-g slots are required. The other two inputs
    # need opposite directions at f or the change of direction.
    def supplies(i, b, g):
        yy = [lambda c: c(left, K(b)),
              lambda c: c(K(K(b)), I),
              lambda c: c(left, K(c(right, K(b)))),
              lambda c: c(left, K(c(right, I)))]
        cc = [lambda f, h: g(lam([o], lambda x: f(x, b))),
              lambda f, h: g(h),
              lambda f, h: f(h(b), g(I)),
              lambda f, h: h(g(lam([o], lambda x: f(b, x))))]
        return lam([C], yy[i]), lam([P, S], cc[i])

    def direct(y, c):
        return y(c)

    for lost, query in ((None, direct), (0, lambda y, c: oriented(y, c, 2, 1)),
                        (1, lambda y, c: oriented(*swap(y, c), 1, 2))):
        term = lam([Y, C], query)
        assert order(term.ty) == 5
        rows = [read(lambda b, g, p: term(*supplies(i, b, g)), 0) for i in range(4)]
        for i, row in enumerate(rows):
            check_row(row, i != lost)
        assert (normal(pack(rows)) == normal(J)) == (lost is None)
    print('obstruction', 12, 'rows and', 3, 'products, one loss per orientation')


def controls():
    counts = Counter()
    for s, t in ((2, 2), (2, 3), (3, 2), (4, 3)):
        fty, rty = basic(s), basic(t)
        cty = arrow(fty, rty, o)
        yty = arrow(cty, o)
        term = lam([yty, cty], lambda y, c: oriented(y, c, s, t))
        assert order(term.ty) == 5
        for j, k, i in product(range(t), range(t), range(s)):
            if j == k:
                continue

            def trial(b, g, p, start, altered, side):
                a, q, r = proj(s, i), proj(t, j), proj(t, k)
                # y sends the callback to r at k first. f there
                # starts another visit at r=j, which supplies f=a.
                def y_body(c, d):
                    return c(const(s, c(d(a), q)), r)
                side_type = arrow(fty, *([o]*(s+1)))
                yy = lam([cty, side_type], y_body)
                dd = lam([fty, *([o]*s)], lambda f, *xs: f(*xs))
                y = (lam([cty], lambda c: yy(c, dd)) if side
                     else lam([cty], lambda c: c(const(s, c(a, q)), r)))

                def arm(f, x):
                    return f(*(x if l == i else b for l in range(s)))

                def body(f, R):
                    if start == 'r':
                        hit = g(lam([o], lambda x: arm(f, R(*([x]*t)))))
                        return R(*(hit if l == j else arm(f, b) for l in range(t)))
                    if start == 'f':
                        # f as root is already enough to jump to the re-entry.
                        return arm(f, g(I))
                    if start == 'pinned':
                        return R(*(arm(f, p if l == j else b) for l in range(t)))
                    if start == 'bare':
                        # Supply a literal f at the outer call below.
                        return g(lam([o], lambda x: arm(f, x)))
                    raise AssertionError(start)
                if start == 'bare':
                    y = lam([cty], lambda c: c(a, q))
                c = lam([fty, rty], body)
                return term(y, c) if altered else y(c)

            for start, altered, side in product(('r', 'f', 'pinned', 'bare'), range(2), range(2)):
                if side and start == 'bare':
                    continue
                row = read(lambda b, g, p: trial(b, g, p, start, altered, side),
                           int(start == 'pinned'))
                ok = not (start == 'bare' and altered)
                check_row(row, ok)
                counts[start, bool(side), ok] += 1
    print('additional typed trials', sum(counts.values()), dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    inside_words()
    example()
    obstruction()
    controls()
    check_tables()
