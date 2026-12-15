"""Tests for paths.md. Python 3.9+, no packages."""
from collections import Counter, defaultdict
from itertools import product
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, check_row, left, read, right

C = arrow(P, S, S, o)
Y = arrow(C, o)
# Local conventions throughout the checks.
MISS, HIT, L, R = 0, 1, 2, 3


def tag_tables():
    # A mask at ground. Unary actions 0..3 are constants, 4..7
    # add the low two bits to the argument. f = D,L,R.
    # Only the arguments used by the two supplies are needed.
    domain = list(dict.fromkeys(
        [(f, z, 4) for f in (MISS, R) for z in range(4)] +
        [(L, v, 4) for v in range(8)] +
        [(MISS, 0, w) for w in range(4)]))
    index = {u: i for i, u in enumerate(domain)}

    def unary(a, z):
        return a if a < 4 else (a & 3) | z

    def app(t, inner):
        # Read c inner (K z) I for all four values of z.
        act = [t[index[inner, z, 4]] for z in range(4)]
        v = next(u for u in range(8)
                 if act == [unary(u, z) for z in range(4)])
        res = t[index[L, v, 4]]
        return t[index[MISS, 0, res]]

    tables = {(0, bytes(len(domain)))}
    while True:
        prev = list(tables)
        for a, t in prev:
            if a == 0:
                for mark in (1, 2):
                    tables.add((mark, bytes(x | mark for x in t)))
            for j in (1, 2):
                tables.add((a, bytes(unary(d[j], val)
                                     for d, val in zip(domain, t))))
            for b, u in prev:
                if not a & b:
                    tables.add((a | b, bytes(x if d[0] == L else
                                            y if d[0] == R else 0
                                            for d, x, y in zip(domain, t, u))))
        if len(prev) == len(tables):
            break
    both = [t for a, t in tables if a == 3]
    results = [sum(app(t, f) == 3 for t in both) for f in (MISS, R)]
    assert results[0] == 0 and results[1] > 0
    print('tag closure', len(domain), 'inputs', len(tables), 'tables',
          len(both), 'both placed, both read (D/R)', results)


def supplied(b, change=False):
    def body(c):
        d = K(K(b))
        u = c(left, lam([o], lambda z: c(right if change else d, K(z), I)), I)
        return c(d, K(b), K(u))
    return lam([C], body)


def typed():
    assert [order(t) for t in (C, Y, arrow(Y, o), J.ty)] == [3, 4, 5, 4]
    n = 0
    for change in (False, True):
        def marked(b, red, blue):
            c = lam([P, S, S], lambda f, v, w: w(f(red(v(b)), blue(b))))
            return supplied(b, change)(c)
        old = lam([o, S, S], marked)
        new = lam([o, S, S], lambda b, red, blue:
                  red(blue(b)) if change else red(b))
        assert normal(old) == normal(new)
    for i, expected in enumerate((True, False, True, True, False)):
        def body(b, g, p):
            def arg(f, v, w):
                return [w(f(g(I), b)), f(g(I), b), w(f(p, b)),
                        w(v(p)), w(f(v(p), b))][i]
            return supplied(b)(lam([P, S, S], arg))
        check_row(read(body, int(i >= 2)), expected)
        n += 1
    common = 0
    for f, v, w in product(range(4), range(3), range(3)):
        ok = [w == HIT or (w == L and x) for x in
              (f in (HIT, L), v in (HIT, L),
               f == HIT or f == L and v in (HIT, L))]
        if ok[0] and ok[1]:
            assert ok[2]
            common += 1
    print('two open readings,', n, 'typed hits/misses, common tests', common)


# Turn a small long body into a tree of *occurrences*. Non-local
# heads 'f' and 'e' are supplied global switch and end. 'h' is a
# ground auxiliary variable. The same old head occurs in both arms.
AR = (2, 2, 1, 0, 1)
END, PIN = 'e', 'h'
OLD = (2, (0,
           ('f', (1, (4, ('f', (2, END), (3,))), (4, (1, (3,), END))),
            (1, (3,), (2, END))),
           (4, ('f', (1, END, (3,)), (0, (3,), END)))))
SITES = {}


def label(a):
    if isinstance(a, str):
        return a
    x, *children = a
    if x == 'f':
        return ('f', *(label(child) for child in children))
    assert len(children) == AR[x]
    s = len(SITES)
    SITES[s] = x
    return (s, *(label(child) for child in children))


TREE = label(OLD)


def ev(a, t, xs, h=MISS):
    while not isinstance(a, str):
        i, *children = a
        v = t if i == 'f' else xs[i]
        if v < L:
            return v
        a = children[v-L]
    return h if a == PIN else HIT


def occ(row):
    return [row[x] for x in SITES.values()]


def exercise(qs, rows, counts, print_terms=False):
    # qs is a list of pairs (tuple index, old assignments).
    supports = {}
    allowed = {}

    def prune(a, active):
        if isinstance(a, str):
            return a
        i, *children = a
        if i == 'f':
            return (i, *(prune(child, active) for child in children))
        src = SITES[i]
        P0 = frozenset(q for q in active if qs[q][1][src] >= L)
        if not P0:
            return PIN
        supports[i] = P0
        allowed[i] = {qs[q][1][src] for q in P0}
        return (i, *(prune(c, {q for q in P0 if qs[q][1][src] == j})
                     if j in allowed[i] else PIN
                     for j, c in enumerate(children, L)))

    tree = prune(TREE, set(range(len(qs))))
    for q, (t, old) in enumerate(qs):
        cut = [a if q in supports.get(i, ()) else MISS
               for i, a in enumerate(occ(old))]
        assert ev(OLD, t, old) == ev(tree, t, cut) == HIT
    colors = defaultdict(set)

    def trace(a, t, old):
        way = []
        while not isinstance(a, str):
            s, *children = a
            if s == 'f':
                if t == HIT:
                    return way, END
                a = children[t-L]
                continue
            colors[s].add(t)
            d = old[SITES[s]]
            assert d != MISS
            if d == HIT or d not in allowed[s]:
                counts['departures'] += d != HIT
                return way, s
            way.append((s, d))
            a = children[d-L]
        return way, a

    paths = [(t, old, *trace(tree, t, old)) for t, old in rows]
    blocks = defaultdict(list)
    root = {}
    for i in sorted(colors):
        key = (supports[i], frozenset(colors[i]))
        part = blocks[key]
        part.append(i)
        root[i] = part[0]
    # Labels inside a block are in syntax order by preorder numbering.
    n = len(set(t for t, _ in rows))
    qn = len(qs)*n
    assert len(blocks) <= 2*qn-1
    counts['blocks'] += len(blocks)
    counts['multi'] += sum(len(p) > 1 for p in blocks.values())
    counts['reused starts'] += len(blocks)-len({SITES[p[0]] for p in blocks.values()})

    def implementations(old, h):
        values = occ(old)
        for part in blocks.values():
            first = None
            for s in part:
                v = old[SITES[s]]
                if v < L:
                    actual = v
                    break
                if v not in allowed[s]:
                    actual = h
                    break
                if first is None:
                    first = v
            else:
                actual = first
            values[part[0]] = actual
        return values

    for q, (t, old) in enumerate(qs):
        actual = implementations(old, MISS)
        assert all(actual[i] == old[SITES[i]]
                   for i, support in supports.items() if q in support)
        assert ev(tree, t, actual) == HIT
    new, terms = set(), set()
    for t, old, path, last in paths:
        need = [MISS]*len(SITES)
        h = MISS
        if isinstance(last, str):
            h = int(last == PIN)
            terms.add((t, tuple(path), h))
            counts['terminal ' + last] += 1
        else:
            a = root[last]
            if a != last:
                path = path[:next(i for i, pair in enumerate(path) if pair[0] == a)]
                counts['earlier stop'] += 1
            need[a] = HIT
        for i, j in path:
            need[i] = j
        new.add((t, tuple(need), h))
        assert ev(tree, t, need, h) == HIT
        actual = implementations(old, HIT)
        assert all(v in (HIT, d) or d == MISS for v, d in zip(actual, need))
        assert ev(tree, t, actual, HIT) == HIT
        counts['rows'] += 1

    assert len(terms) <= qn
    assert len(new) <= qn*(2*n+1)
    counts['new'] += len(new)
    counts['cases'] += 1
    if print_terms:
        return typed_body(tree, qs, rows, new, blocks, allowed)


def typed_body(tree, qs, rows, new, blocks, allowed):
    # Print the actual first-order implementations into the term.
    # Wrap the whole ground answer in the re-entered callback of section 6.
    def test(t, old, phase, mode, h=MISS):
        def body(b, g, p):
            value = p if phase else g(I)

            def low(arity, choice):
                z = [b, value][int(choice == HIT)]
                if not arity:
                    return z
                if arity == 1:
                    return I if choice == L else K(z)
                return [K(K(b)), K(K(value)), left, right][choice]

            f = low(2, t)

            def print_expr(a, heads, helper):
                if isinstance(a, str):
                    return value if a == END else helper
                i, *sons = a
                fn = f if i == 'f' else heads[i]
                return fn(*(print_expr(x, heads, helper) for x in sons))

            if mode == 'reduced':
                heads = [low(AR[SITES[s]], v) for s, v in enumerate(old)]
                result = print_expr(tree, heads, low(0, h))
            else:
                base = [low(arity, d) for arity, d in zip(AR, old)]
                helper = print_expr(OLD, base, b)
                result = helper
                if mode == 'expanded':
                    heads = occ(base)
                    for part in blocks.values():
                        def term(*zs):
                            def go(k, saved):
                                i = part[k]
                                children = []
                                for j in range(AR[SITES[i]]):
                                    output = zs[j] if k == 0 else saved
                                    if L+j not in allowed[i]:
                                        child = helper
                                    elif k+1 < len(part):
                                        child = go(k+1, output)
                                    else:
                                        child = output
                                    children.append(child)
                                return base[SITES[i]](*children)
                            return go(0, None)
                        heads[part[0]] = lam([o]*AR[SITES[part[0]]], term)
                    result = print_expr(tree, heads, helper)

            return supplied(b)(lam([P, S, S], lambda a, v, w: w(a(result, b))))
        return read(body, phase)

    results = []
    for phase, sample in enumerate((qs, rows[::max(1, len(rows)//9)])):
        for t, old in sample:
            for mode in ('original', 'expanded'):
                results.append(test(t, old, phase, mode))
    for t, need, h in sorted(new):
        results.append(test(t, need, 1, 'reduced', h))
    for trial in results:
        check_row(trial, True)
    return results


def paths():
    # R includes every hit of the sample inside tuples on the old syntax.
    rows = [(t, xs) for t in (HIT, L, R)
            for xs in product(*(range(r+2) for r in AR))
            if ev(OLD, t, xs) == HIT]
    originals = [(t, xs) for t in (HIT, L, R)
                 for xs in product(*((MISS, *range(L, r+2)) for r in AR))
                 if ev(OLD, t, xs) == HIT]
    counts = Counter()
    for q, other in product(originals, repeat=2):
        exercise([q, other], rows, counts)
    sample = [(L, (L, L, L, MISS, L)), (R, (L, R, L, MISS, MISS)),
              (L, (R, L, L, MISS, L))]
    assert all(q in originals for q in sample)
    printed = exercise(sample, rows, counts, print_terms=True)
    for i in range(0, len(printed), 2):
        assert normal(pack(printed[i:i+2])) == normal(J)
    assert min(counts[k] for k in ('multi', 'departures', 'earlier stop',
                                    'reused starts', 'terminal h', 'terminal e')) > 0
    print('initial before/inside options', len(originals), len(rows), dict(counts))
    print('typed original/reduced/reconstructed', len(printed),
          'products', (len(printed)+1)//2)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    tag_tables()
    typed()
    paths()
