"""Checks for cuts.md. No external packages. Codes: miss 0, hit 1, left 2, right 3."""
from itertools import product
from rows import K, I, G, S, P, left, right, check_row, lam, o, arrow, order, read

H = arrow(arrow(P, o), o)
X = arrow(H, S, o)


def blocked_by_track(rows, arities):
    # Check partial assignments without enumerating the sublists they name.
    for track in product(*[[0, *range(2, a + 2)] for a in arities]):
        sub = [r for r in rows if all(not t or t == x for t, x in zip(track, r))]
        if sub and all(t or any(r[j] == 0 for r in sub) for j, t in enumerate(track)):
            return True
    return False


def branches(rows):
    """Construct by strict splits. None indicates failure."""
    if not rows:
        return ()
    for j, col in enumerate(zip(*rows)):
        values = set(col)
        if 0 in values or (1 not in values and len(values) == 1):
            continue
        children = []
        for v in sorted(values - {1}):
            sub = [r for r in rows if r[j] == v]
            child = branches(sub)
            if child is None:
                return None
            children.append((v, child))
        return (j, tuple(children))
    return None


def closure(rows):
    # The global H is supplied as lambda c. c a, where a has type P.
    # Inline H. With a:P, v:S and a spare, long bodies are first order.
    # Saturate their joint truth vectors without testing for obstructions.
    a, v = zip(*rows)
    def on(xs, k):
        return sum(1 << i for i, x in enumerate(xs) if x == k)
    h, l, r = [on(a, k) for k in (1, 2, 3)]
    t, p = [on(v, k) for k in (1, 2)]
    terms = {0}
    while True:
        old = list(terms)
        for x in old:
            terms.add(t | (p & x))
            terms.update(h | (l & x) | (r & y) for y in old)
        if len(old) == len(terms):
            return terms


def controls():
    assert (order(H), order(X)) == (4, 5)
    rows = list(product(range(4), range(3)))
    terms = closure(rows)
    yes = 0
    for mask in range(1 << len(rows)):
        sub = [r for i, r in enumerate(rows) if (mask >> i) & 1]
        possible = any(mask & u == mask for u in terms)
        assert possible == (branches(sub) is not None)
        # The global binary operator itself suffices as a probe in this example.
        assert possible != blocked_by_track(sub, (2, 1))
        yes += possible
    print(len(terms), 'tables,', yes, 'yes and', 4096 - yes, 'no lists')


def cycles():
    cases = 0
    for n in range(2, 8):
        cycle = [tuple(1 if i == j else 0 if (i + 1) % n == j else 2
                       for j in range(n)) for i in range(n)]
        assert blocked_by_track(cycle, (1,) * n)
        assert branches(cycle) is None
        for i in range(n):
            sub = cycle[:i] + cycle[i+1:]
            assert not blocked_by_track(sub, (1,) * n)
            assert branches(sub) is not None
        cut = cycle[:-1] + [(2,) + cycle[-1][1:]]
        assert not blocked_by_track(cut, (1,) * n)
        assert branches(cut) is not None

        def query(b, g, pin):
            v = [K(b), K(pin), I]
            def compose(*fs):
                z = b
                for f in reversed(fs):
                    z = f(z)
                return z
            return lam([S]*n, compose)(*(v[x] for x in row))
        for row in cut:
            check_row(read(query, 1), True)
            cases += 1
        for i, row in enumerate(cycle):
            check_row(read(query, 1), i != n-1)
            cases += 1
    return cases


def mixed():
    # Dark colors give a = bottom and a = right. No total splitter on both.
    # First color has only the original source. Restoring it changes the result.
    w = lam([H, S, o], lambda h, v, b: h(lam([P], lambda a: a(b, v(b)))))
    for level, restore, hit in [(0, True, True), (0, False, False), (1, False, True)]:
        def call(b, g, p):
            a = right if level else K(K(g(I) if restore else b))
            return w(lam([arrow(P, o)], lambda c: c(a)), K(p if level else b), b)
        check_row(read(call, level), hit)
    assert blocked_by_track([(0, 0), (3, 1)], (2, 1))
    # At the same first color add an actual local return on the unary column.
    # If a common term solved these three, its first color with a = bottom
    # would have to reach v. With v = bottom the primary cannot use that head.
    assert blocked_by_track([(0, 0), (3, 1), (0, 1)], (2, 1))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    controls()
    mixed()
    print('PASS: 4096 lists, 3 mixed evaluations and', cycles(), 'cycle evaluations')
