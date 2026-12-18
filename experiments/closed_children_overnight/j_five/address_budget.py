"""Two comparable supplies, an incomparable pair and the §26 count, Python 3.9+.

The graph check uses the relaxed refinement rules. It does not enumerate
all realizable conflicts for any type or run a matching decision.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, check_row, left, read, right
from branch_sites import trees
from terminal import active_test, operation

TY = (P,)*3
CB = arrow(*TY, o)
YU = arrow(CB, o)
L, R = left, right


def k(x):
    return K(K(x))


def head(first, b, g):
    def body(c):
        d = k(b)
        ret = lam([o, o], lambda x, _: c(L, L, k(x)))
        u = k(g(lam([o], lambda x: c(R, k(x), L)))) if first else d
        v = c(R, L, L) if first else g(I)
        return c(L, k(c(R, ret, u)), k(v))
    return lam([CB], body)


def child(y, b):
    def branch(f, r, t):
        def body(d, u, v):
            return d(f(v(b, b), u(b, b)), v(r(u(t(b, b), b), b), b))
        return y(lam(TY, body))
    return lam(TY, branch)


def alternate(y, b):
    other = y(lam(TY, lambda d, u, v: d(u(b, b), v(u(b, b), b))))
    return lam(TY, lambda f, r, t: f(t(b, b), other))


def two():
    assert (order(CB), order(YU), order(arrow(YU, o))) == (3, 4, 5)
    stats = Counter()
    for witness in (child, alternate):
        hit = []
        for fst in (True, False):
            for outer, inner in product((0, 1), repeat=2):
                def row(b, g, p):
                    yes = head(fst, b, g)
                    no = head(fst, b, lam([S], lambda _: b))
                    return (yes if outer else no)(witness(yes if inner else no, b))
                expr = read(row, 0)
                expected = inner if witness == child or fst else outer
                check_row(expr, bool(expected))
                if outer and inner:
                    hit.append(expr)
            if witness == child:
                def actual(b, g, p):
                    return child(head(fst, b, g), b)
                def wanted(b, g, p):
                    return (lam(TY, lambda f, r, t: f(r(t(b, b), b), g(lam([o], lambda x: r(x, b)))))
                            if fst else lam(TY, lambda f, r, t: f(g(I), b)))
                assert normal(lam([o, G, o], actual)) == normal(lam([o, G, o], wanted))
                y = normal(lam([o], lambda b: head(fst, b, lam([S], lambda _: b))))[1]
                c = normal(lam([o, G, o], actual))[1]
                assert active_test(y, c, (2, 2, 2), stats) == (not fst)
        assert normal(pack(hit)) == normal(J)
        print(witness.__name__, 'hits and sources, order', order(arrow(YU, o)))
    for fst in (True, False):
        def strict(b, g, p):
            y = head(fst, b, lam([S], lambda _: b))
            return child(y, b)(L, L, k(p))
        check_row(read(strict, 1), fst)
    assert stats == {'outer tested': 2, 'outer rejected': 1, 'side chosen': 1}
    print(dict(stats))


def one():
    def use(t, args, b):
        return args[t[0]](*(use(c, args, b) for c in t[1:])) if t else b
    counts = [0, 0, 0]
    for t in trees((2, 2, 2), inside=False):
        hits = []
        for fst in (True, False):
            def body(b, g, p):
                return head(fst, b, g)(lam(TY, lambda *u: use(t, u, b)))
            row = read(body, 0)
            val = normal(row) == normal(lam([o, G], lambda b, g: g(I)))
            check_row(row, val)
            hits.append(val)
        assert not all(hits)
        counts[0] += 1
        for i, v in enumerate(hits, 1):
            counts[i] += v
    assert counts == [244, 57, 117]
    print('all, first alone, second alone', counts)


FOUR = (P,)*4
C4 = arrow(*FOUR, o)


def supply4(early, b, g, wider=False):
    """early selects the A row. wider makes the dark supplies incomparable."""
    def body(c):
        d = k(b)
        h = lam([o, o], lambda x, _: c(L, L, k(x), d))
        u = lam([o, o], lambda x, _: c(R, d, d, k(x)))
        r = lam([o], lambda x: c(R, R, L, k(x)))
        v = lam([o], lambda x: c(R, R, R, k(x)))
        if early:
            term = g(r) if wider else v(g(r))
            value = c(R, L, k(c(R, R, L, L)), k(term))
        else:
            value = c(R, L, k(g(v)), k(v(b)))
        return c(L, k(c(R, h, d, d if wider else L)), k(value), u)
    return lam([C4], body)


def child4(y, b):
    def branch(f, r, t, u):
        def body(d, a, v, w):
            return d(v(b, b), a(f(v(b, b), w(b, b)),
                                v(r(w(t(b, b), b), b), u(w(b, b), b))))
        return y(lam(FOUR, body))
    return lam(FOUR, branch)


def other4(y, b):
    e = y(lam(FOUR, lambda f, r, t, u: f(t(b, b), u(b, b))))
    return lam(FOUR, lambda f, r, t, u: f(t(b, b), r(t(b, b), t(e, u(b, b)))))


def queries(y, b, kind):
    def query(f, r, t, u, probe, saved):
        if kind < 3:
            return (b, probe, saved)[kind]
        if kind < 7:
            return (f, r, t, u)[kind-3](probe, saved)
        if kind == 7:
            return child4(y, b)(L, L, k(saved), k(b))
        return y(lam(FOUR, lambda a, v, w, z: a(v(probe, b), z(saved, b))))
    return lam([*FOUR, o, o], query)


def conflict4():
    stats = Counter()
    samples = {True: set(), False: set()}
    for build in (child4, other4):
        hit = []
        for early in (True, False):
            for outer, inner in product((0, 1), repeat=2):
                def row(b, g, p):
                    yes = supply4(early, b, g)
                    no = supply4(early, b, lam([S], lambda _: b))
                    return (yes if outer else no)(build(yes if inner else no, b))
                expr = read(row, 0)
                check_row(expr, bool(inner if build == child4 or early else outer))
                if outer and inner:
                    hit.append(expr)
        assert normal(pack(hit)) == normal(J)
    for early in (True, False):
        def actual(b, g, p):
            return child4(supply4(early, b, g), b)
        def target(b, g, p):
            if early:
                return lam(FOUR, lambda f, r, t, u: f(r(t(b, b), b),
                                                        u(g(lam([o], lambda x: r(x, b))), b)))
            return lam(FOUR, lambda f, r, t, u: f(g(lam([o], lambda x: u(x, b))), u(b, b)))
        assert normal(lam([o, G, o], actual)) == normal(lam([o, G, o], target))
        y = normal(lam([o], lambda b: supply4(early, b, lam([S], lambda _: b))))[1]
        c = normal(lam([o, G, o], actual))[1]
        assert active_test(y, c, (2,)*4, stats) == (not early)
        op = operation(FOUR, fresh=False, label=(0, 1) if early else None, queries='outer')
        for l, r in product(range(9), repeat=2):
            def test(b, g, p):
                q = queries(supply4(early, b, lam([S], lambda _: b)), b, l)
                if early:
                    return q(L, L, k(p), k(b), b, p)
                return q(L, k(b), k(b), L, p, b)

            def apply(b, g, p):
                h = supply4(early, b, lam([S], lambda _: b))
                m = actual(b, g, p)
                a = child4(h, b)
                qs = [queries(h, b, (l, r)[i % 2]) for i in range(8)]
                return op(b, h, a if early else m, a, m, *qs)
            for level, fn in enumerate((apply, test)):
                row = read(fn, level)
                ok = normal(row) == normal(lam([o, G], lambda b, g: g(I)))
                check_row(row, ok)
                if not level:
                    hit = ok
                    if ok:
                        samples[early].add((l, r))
                else:
                    assert not hit or ok
                stats['queries' if level else 'applications'] += 1

    # A relaxed closure on pairs of simultaneous outcomes. A at left
    # extends the B-tree on the right, even at arbitrary old b leaves.
    pairs = {(0, 0), (1, 0), (0, 1)}
    while True:
        old = set(pairs)
        for a, b in old:
            pairs.update(((a, b), (a, 0), (1, 0), (0, b)))
        if pairs == old:
            break
    assert (1, 1) not in pairs
    assert all(samples.values()) and samples[True].isdisjoint(samples[False])
    print('four slots', dict(stats), 'individual successes', *map(len, samples.values()))


def both_queries():
    """Let all replacements see the fresh vector too. Change one return route."""
    for wider in (False, True):
        stats = Counter()
        found = {True: set(), False: set()}
        for early in (True, False):
            def actual(b, g, p):
                return child4(supply4(early, b, g, wider), b)

            def goal(b, g, p):
                if early:
                    def m(f, r, t, u):
                        x = g(lam([o], lambda z: r(z, b)))
                        return f(r(t(b, b), b), x if wider else u(x, b))
                    return lam(FOUR, m)
                return lam(FOUR, lambda f, r, t, u: f(g(lam([o], lambda x: u(x, b))), u(b, b)))
            assert normal(lam([o, G, o], actual)) == normal(lam([o, G, o], goal))
            y = normal(lam([o], lambda b: supply4(early, b, lam([S], lambda _: b), wider)))[1]
            c = normal(lam([o, G, o], actual))[1]
            assert active_test(y, c, (2,)*4, stats) == (not early)
            for build in (child4, other4):
                for outer, inner in product((0, 1), repeat=2):
                    def row(b, g, p):
                        yes = supply4(early, b, g, wider)
                        no = supply4(early, b, lam([S], lambda _: b), wider)
                        return (yes if outer else no)(build(yes if inner else no, b))
                    check_row(read(row, 0), bool(inner if build == child4 or early else outer))

            def query(kind, h, b):
                def body(*data):
                    saved = data[-1]
                    if kind < 9:
                        return queries(h, b, kind)(*data[:4], *data[-2:])
                    z = data[4+kind-9]
                    return z(saved, saved)
                return lam([*FOUR, *FOUR, o, o], body)

            op = operation(FOUR, fresh=False, label=(0, 1) if early else None, queries='both')
            for l, r in product(range(13), repeat=2):
                def test(b, g, p):
                    h = supply4(early, b, lam([S], lambda _: b), wider)
                    q = query(l, h, b)
                    if early:
                        return q(L, L, k(p), k(b), R, k(p), k(b), k(b) if wider else L, b, p)
                    return q(L, k(b), k(b), L, R, k(b), k(b), k(p), p, b)

                def run(b, g, p):
                    h = supply4(early, b, lam([S], lambda _: b), wider)
                    m, a = actual(b, g, p), child4(h, b)
                    qs = [query((l, r)[i % 2], h, b) for i in range(8)]
                    return op(b, h, a if early else m, a, m, *qs)
                for level, fn in enumerate((run, test)):
                    row = read(fn, level)
                    ok = normal(row) == normal(lam([o, G], lambda b, g: g(I)))
                    check_row(row, ok)
                    if level == 0:
                        hit = ok
                        if ok:
                            found[early].add((l, r))
                    else:
                        assert not hit or ok
                    stats['queries' if level else 'applications'] += 1
        common = found[True] & found[False]
        assert all(found.values())
        assert (not common if wider else (12, 1) in common)
        print('two vectors', 'incomparable' if wider else 'comparable',
              dict(stats), *map(len, found.values()), 'joint', len(common))


def partition_count():
    """Compare the component count to all binary cuts, then combine schedules."""
    stats = Counter()
    for n in range(2, 5):
        edges = tuple((1 << i) | (1 << j) for i, j in combinations(range(n), 2))
        sets = sorted(range(1, 1 << n), key=lambda c: (bin(c).count('1'), c))
        # List partial orders contained in the displayed linear order.
        # The family includes a chain and the discrete order.
        orders = []
        for flags in product((False, True), repeat=len(edges)):
            pairs = [e for e, flag in zip(edges, flags) if flag]
            closes = sets[:]
            for e in pairs:
                lo = e & -e
                for j, x in enumerate(closes):
                    if x & lo:
                        closes[j] |= e
            if closes in orders:
                continue
            orders.append(closes)
        stats['orders'] += len(orders)
        for chosen in product((False, True), repeat=len(edges)):
            graph = frozenset(e for e, yes in zip(edges, chosen) if yes)
            totals = [0, 0]
            previous = []
            ranks = {}
            for c in sets:
                # Join the endpoints of each induced edge to get components.
                parts = [{i} for i in range(n) if c & (1 << i)]
                rank = len(parts)
                active = frozenset(e for e in graph if e & c == e)
                for e in active:
                    joined = set().union(*(p for p in parts if any(e & (1 << i) for i in p)))
                    parts = [p for p in parts if p.isdisjoint(joined)] + [joined]
                rank -= len(parts)
                # Forget the components. Try each binary separation on C.
                cuts = {frozenset(e for e in active if 0 < (x & e) < e)
                        for x in range(1, c) if x & c == x}

                @lru_cache(None)
                def longest(done):
                    return max(((cut,) + longest(done | cut) for cut in cuts if cut - done),
                               key=len, default=())

                schedule = longest(frozenset())
                assert len(schedule) == rank
                for cut in schedule:
                    unavailable = set().union(*(p for d, p in previous if c & d == c))
                    assert cut - unavailable
                    previous.append((c, cut))
                ranks[c] = rank
                totals[0] += rank
                if c | (c-1) == (1 << n)-1:  # nonempty final segment
                    totals[1] += rank
                stats['induced'] += 1
            stats['graphs'] += 1
            for closes in orders:
                up = dict(zip(sets, closes))
                # Two different methods. First take minima of each upset.
                # Then discard any subset containing a comparable pair.
                minimal = set()
                for c in sets:
                    if c != up[c]:
                        continue
                    minimal.add(sum(x for x in sets if x & (x-1) == 0 and x & c and
                                    up.get(c ^ x, 0) != c))
                antichains = {c for c in sets if all(
                    e & c != e or up[e & -e] != up[e] for e in edges)}
                assert minimal == antichains
                amount = sum(ranks[x] for x in antichains)
                width = max(bin(x).count('1') for x in minimal)
                assert amount <= totals[0]
                if width <= 2:
                    assert amount == len(graph & antichains)
                stats['graph and order'] += 1
            if n == 3:
                assert totals[0] == (0, 2, 4, 5)[len(graph)]
            if len(graph) == len(edges):
                assert totals == [(n-2)*2**(n-1)+1, n*(n-1)//2]
    print('relaxed refinements', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    two()
    one()
    conflict4()
    both_queries()
    partition_count()
