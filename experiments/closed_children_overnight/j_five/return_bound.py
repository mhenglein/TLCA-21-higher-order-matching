"""Small independent checks for the direct return bound. Python 3.9+, -B.

This tests the last payment calculation on abstract exit comparisons
and depth after substitution on typed terms. It does not generate the
diagrams or decide matching. See the scope in order-five-j.tex.
"""
from functools import lru_cache
from itertools import combinations, product
from random import Random

from replay import S, arrow, lam, normal, o, order

# Two words, each with two pieces. The same top-level entries a,b can
# be shared on all four tracks. The orders in the first pieces disagree.
# The order of the two children of an expanded key can disagree too.
TRACKS = (('ab', 'b'), ('ba', 'a'))
NIL = ()  # no reading


def place(track, pos, keys, serial):
    """Number the position on its own word. No cross-word comparison."""
    if not pos:
        return None
    piece, entry, key, arm = pos
    return (piece, TRACKS[track][piece].index(entry),
            keys[entry][key], arm ^ track, serial)


def shuffles():
    # All weak interleavings of two strictly increasing pairs.
    for size in (2, 3, 4):
        for c, p in product(combinations(range(size), 2), repeat=2):
            if len(set(c + p)) == size:
                yield c, p


ORDERS = list(shuffles())
assert len(ORDERS) == 13
PAIRS = [({'a': x, 'b': y}, {'a': z, 'b': w})
         for (x, z), (y, w) in product(ORDERS, repeat=2)]
LOW = {'a': (0, 1), 'b': (0, 1)}
HIGH = {'a': (2, 3), 'b': (2, 3)}


def exact(child, parent, ck, pk):
    """First actual payer reading before every retained reference."""
    for r, row in enumerate(parent):
        if not row:
            continue
        if not child[r]:
            return False
        early = min(place(r, x, ck, 1) for x in child[r])
        if any(early >= place(r, y, pk, 0) for y in row):
            return False
    return True


def route(pt):
    return tuple(min((place(r, x, LOW, 0)[:2] for x in row), default=NIL)
                 for r, row in enumerate(pt))


def fits(supply, need):
    return all(not b or (a and a <= b) for a, b in zip(supply, need))


@lru_cache(None)
def can_precede(supply, need):
    # Recompute on actual keys, including crossed inner orders. This
    # predicate does not use the proposed compressed record.
    return any(exact(supply, need, ck, pk) for ck, pk in PAIRS)


def positions():
    ends = []
    for t in TRACKS:
        cuts = [NIL]
        for i, pieces in enumerate(t):
            for e in pieces:
                cuts.append(((i, e, i, int(e == 'b')),))
        cuts.append(((0, 'a', 1, 0), (1, t[1], 0, 1)))
        cuts.append(((0, 'b', 1, 1), (0, 'a', 0, 0)))
        ends.append(cuts)
    return list(product(*ends))


PTS = positions()


def crossing():
    shared = 0
    forced_early = 0
    yes = 0
    for c, p in product(PTS, repeat=2):
        ok = can_precede(c, p)
        assert ok == fits(route(c), route(p)) == exact(c, p, LOW, HIGH)
        yes += ok
        if ok and any(a and a == b for a, b in zip(route(c), route(p))):
            shared += 1
        if ok and not exact(c, p, LOW, LOW):
            forced_early += 1
    # With reverse order of *keys*, a single common tie on both
    # readers would fail. No such reverse entry is allowed here.
    assert not any(x < y and -x < -y for x, y in product(range(4), repeat=2))
    return len(PTS)**2, yes, shared, forced_early


# Each row is (slot, costs covered, placement readings, new marks).
# A new mark specifies (allowed slot set, cost bits, retained references).
# These finite records model one exit after the separate tests of the
# bounded payers and the local table. An edge may be used many times.
def compatible(row, debt):
    return bool(debt[0] & (1 << row[0])) and (row[1] & debt[1]) == debt[1]


def full(rows):
    """Unfolding by single-step extension of the actual comparisons."""
    admitted = {}
    while True:
        new = {}
        for i, row in enumerate(rows):
            if i in admitted:
                continue
            children = []
            for debt in row[3]:
                eligible = [admitted[j] for j in admitted if compatible(rows[j], debt)
                            and can_precede(rows[j][2], debt[2])]
                if not eligible:
                    break
                children.append(min(eligible))
            else:
                new[i] = 1 + sum(children)
        if not new:
            return admitted
        admitted.update(new)


def short(rows):
    """Saturate incoming requests instead, then print one call per request."""
    demands = {(allow, bits, route(p))
               for row in rows for allow, bits, p in row[3]}
    cert = {}
    for rank in range(len(demands)+1):
        fresh = {}
        for bill in sorted(demands - cert.keys()):
            for i, row in enumerate(rows):
                if (compatible(row, bill) and fits(route(row[2]), bill[2])
                        and all((a, b, route(p)) in cert for a, b, p in row[3])):
                    fresh[bill] = (rank, i)
                    break
        if not fresh:
            break
        cert.update(fresh)
    roots = {i for i, row in enumerate(rows)
             if all((a, b, route(p)) in cert for a, b, p in row[3])}
    live = set()
    work = [rows[i] for i in roots]
    while work:
        for a, b, p in work.pop()[3]:
            key = (a, b, route(p))
            if key not in live:
                live.add(key)
                work.append(rows[cert[key][1]])

    # Check every edge of that single graph by literal word order.
    # Leaves get the earliest bands. The distinct roots are last.
    graph = [(d, rows[cert[d][1]]) for d in sorted(live, key=cert.get)]
    graph.extend((None, rows[i]) for i in sorted(roots))

    def band(j):
        return {x: (2*j, 2*j+1) for x in 'ab'}

    number = {d: j for j, (d, _) in enumerate(graph) if d is not None}
    for i, (_, row) in enumerate(graph):
        for debt in row[3]:
            a, b, p = debt
            j = number[(a, b, route(p))]
            assert j < i
            child = graph[j][1]
            assert compatible(child, debt)
            assert exact(child[2], p, band(j), band(i))
    slots = max(row[0] for row in rows) + 1
    # Any subset of slots, two cost bits and four end choices per word.
    assert len(graph) <= len(roots) + 2**slots*4*4**2
    return roots, len(graph)


def graphs():
    rng = Random(210522)
    accepted = shared = 0
    for _ in range(800):
        def debt():
            return (rng.randrange(1, 4), rng.randrange(4), rng.choice(PTS))

        rows = [(rng.randrange(2), rng.randrange(4), rng.choice(PTS),
                 tuple(debt() for _ in range(rng.randrange(4))))
                for _ in range(7)]
        old = full(rows)
        roots, nodes = short(rows)
        assert set(old) == roots
        accepted += len(old)
        shared += nodes < sum(old.values())

    point = (((0, 'a', 0, 1),), ((0, 'a', 1, 0),))
    loop = [(0, 0, point, ((1, 0, point),))]
    assert not full(loop) and short(loop) == (set(), 0)
    # A family with one candidate per stage. The same earlier record
    # settles both new marks and is used only once in the printed graph.
    chain = [(0, 0, point, ())]
    for i in range(1, 13):
        chain.append((i, 0, point, ((1 << (i-1), 0, point),)*2))
    assert full(chain)[12] == 8191
    roots, nodes = short(chain)
    assert len(roots) == 13 and nodes == 25
    return 800, accepted, shared, 8191, nodes


def series(a, count):
    return sum(a**i for i in range(count))


def charges():
    # Charge the display proof with all extra keys at the largest legal
    # preceding rank. Independently unfold each small dependency forest.
    def restored(a, j):
        return 1 if j == 0 else 1 + sum(restored(a, j-1) for _ in range(a))

    cases = 0
    for a, s, p in product(range(1, 5), range(6), range(5)):
        extra = 0 if not s else a*p*restored(a, s-1)
        assert a*p + a*extra == a*p*series(a, s+1)
        # Components can still need a connecting walk for zero demands.
        acts = extra + a*(2*extra+1)
        assert p + a*acts <= (1+a*((1+2*a)*a*series(a, s)+a))*(p+1)
        cases += 1
    return cases


def height(t):
    def down(n):
        return 1 + max((down(x) for x in n[1]), default=0)
    return down(normal(t)[1])


def measure(t):
    """Interpret normal depth directly, without expanding a copied tree."""
    def head(ty, peak=0):
        if ty == o:
            return 1 + peak
        a, b = ty
        return lambda z: head(b, max(peak, read(a, z)))

    def read(ty, value):
        if ty == o:
            return value
        return read(ty[1], value(head(ty[0])))

    def visit(s, env):
        if s.head == 'var':
            return env[s]
        u, v = s.args
        if s.head == 'lam':
            return lambda x: visit(v, {**env, u: x})
        assert s.head == 'app'
        return visit(u, env)(visit(v, env))

    return read(t.ty, visit(t, {}))


def copies():
    """Test nested uses, including substitution under binders."""
    def fold(f, n, x):
        for _ in range(n):
            x = f(x)
        return x

    c = arrow(S, o, o)
    assert order(c) == 3
    additive_failures = 0
    largest = 0
    checks = quoted = 0
    for k, d in product(range(1, 6), range(1, 5)):
        base = lam([S, o], lambda f, x: fold(f, k, x))
        op = lam([c, S, o], lambda g, f, x: fold(g, d, f)(x))
        assert height(base) == k+1 and order(op.ty) == 4
        h, b = height(base), height(op)
        assert b == d+2
        new = measure(op(base))
        assert new == k**d+1
        assert new+1 <= (h+1)**b
        if new <= 165:
            assert new == height(op(base))
            quoted += 1
        additive_failures += new > h+b
        largest = max(largest, new)
        checks += 1
    # Pair of binary slots followed by a ground slot.
    p = arrow(o, o, o)
    cb = arrow(p, p, o, o)
    assert order(cb) == 3
    for i, j, k, l in product(range(3), repeat=4):
        def child(f, g, x):
            a = [x, f(x, x), g(x, f(x, x))][i]
            return [a, g(a, x), f(g(x, a), a)][j]

        def template(z, f, g, x):
            # A fresh argument contains a second use of the same hole.
            r = lam([o, o], lambda u, v: z(g, f, [u, v, g(v, u)][k]))
            return z(r, g, [x, z(g, r, x), f(z(r, g, x), x)][l])

        base = lam([p, p, o], child)
        op = lam([cb, p, p, o], template)
        h, b = height(base), height(op)
        new = measure(op(base))
        if new <= 10:
            assert new == height(op(base))
            quoted += 1
        assert new+1 <= (h+1)**b
        largest = max(largest, new)
        additive_failures += new > h+b
        checks += 1
    assert additive_failures
    return checks, quoted, largest, additive_failures


if __name__ == '__main__':
    print('pairs, accepted, ties, need earlier keys', *crossing())
    print('systems, accepted roots, shared, one tree, graph for all roots', *graphs())
    print('charge checks', charges())
    print('typed substitutions, quoted, max depth, additive failures', *copies())
