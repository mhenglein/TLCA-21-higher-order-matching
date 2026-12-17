"""Small cross-checks for siblings.md. Python 3.9+."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product

from merge import m
from ray import branch, family, mask, node, path_tests, profiles, value
from replay import I, K, S, arrow, lam, normal, o, order
from rows import PAIRS, P, at, left, read, right
from support import check_row

D, H, L, R = range(4)
WIDTHS = (2, 1)
GROUPS = family()
TREES = tuple(dict.fromkeys(t for group in GROUPS for t in group))
UNIVERSE = frozenset(mask(t, PAIRS) for t in TREES)
assert len(UNIVERSE) == 24


def paths(remaining=(0, 1)):
    yield ()
    for i in remaining:
        for j, tail in product(range(2, 2+WIDTHS[i]),
                               paths(tuple(k for k in remaining if k != i))):
            yield ((i, j),) + tail


def table(fn):
    return frozenset(t for t in UNIVERSE if fn(t))


def get(y, c):
    return int(mask(c, PAIRS) in y)


@lru_cache(None)
def probe(y, path, i):
    codes = []
    for arm in range(2, 2+WIDTHS[i]):
        part = (H if k == arm else D for k in range(2, 2+WIDTHS[i]))
        codes.append(get(y, branch(path, node(i, *part), WIDTHS, H)))
    if not any(codes):
        return D
    if get(y, branch(path, node(i, *([D]*WIDTHS[i])), WIDTHS, H)):
        return H
    assert sum(codes) == 1
    return 2 + codes.index(1)


def profile(y):
    needed, failed, selected = set(), set(), {}
    for path in paths():
        for off in (D, H):
            low, high = [get(y, branch(path, v, WIDTHS, off)) for v in (D, H)]
            assert low <= high
            if not high:
                failed.add((path, off))
            if low != high:
                needed.add((path, off))
        for i in (0, 1):
            if i not in dict(path):
                j = probe(y, path, i)
                if j >= L:
                    selected[path, i] = j
    return needed, failed, selected


def compatible(a, b):
    if a[0] & b[1] or a[1] & b[0]:
        return False
    return all(b[2].get(k, v) == v for k, v in a[2].items())


def choose(group, ys):
    path = ()
    current = [t for t in group if any(get(y, t) for y in ys)]
    while True:
        assert all(get(y, branch(path, H, WIDTHS, H)) for y in ys)
        active = [t for t in current if isinstance(t, tuple)]
        if not active:
            return path
        i = active[0][0]
        assert all(u == i for u, _ in active)
        answers = {probe(y, path, i) for y in ys}
        if not answers - {D, H}:
            return path
        assert D not in answers
        j, = answers - {H}
        current = [arms[j-2] for _, arms in active]
        path += ((i, j),)


@lru_cache(None)
def forces(tests):
    # All 24 possible callbacks, not just members of the group.
    return frozenset(t for t in UNIVERSE if tests & t == tests)


@lru_cache(None)
def fresh(y, c, a, path):
    dirs = dict(path)

    def written(i, x, z):
        v = m(z, x)  # beta first
        return D if v >= L and v != dirs.get(i) else v
    tests = 0
    for b in PAIRS:
        v = tuple(written(i, x, z) for i, (x, z) in enumerate(zip(a, b)))
        if value(c, v):
            tests |= at(*b)
    assert forces(tests) <= y, (c, a, path)


def pairs():
    ys = list(map(table, profiles(True))) + [UNIVERSE]
    assert len(set(ys)) == len(ys) == 97
    data = {y: profile(y) for y in ys}
    stats = Counter()
    for y, z in combinations_with_replacement(ys, 2):
        if not compatible(data[y], data[z]):
            continue
        stats['pairs'] += 1
        for group in GROUPS:
            path = choose(group, (y, z))
            v = path_tests(path, None, WIDTHS)
            tests = sum(at(*a) for a in v)
            assert forces(tests) <= y & z
            stats['paths'] += 1
            for t, c in product({y, z}, group):
                if get(t, c):
                    for a in v:
                        fresh(t, c, a, path)
                        stats['reuse'] += 1
    print('probe conditions and reuse', dict(stats))
    assert stats == {"pairs": 1355, "paths": 2710, "reuse": 116470}


SIMPLE = arrow(P, o)
E = arrow(P, P, o)


def combine(big, small, a, first):
    def proxy(x, y):
        child = big(small(x, a), small(a, y))
        return small(child, child) if first else child
    return lam([o, o], proxy)


def variants(b, g, p):
    for side in (left, right):
        def active(x, f):
            if side == left:
                return g(lam([o], lambda z: x(f(z, b), b)))
            return g(lam([o], lambda z: x(b, f(b, z))))
        yield lam([SIMPLE, o], lambda c, d: c(side)), lam([P, P], active), b
    yield lam([SIMPLE, o], lambda c, d: c(K(K(d)))), lam([P, P], lambda x, f: f(b, b)), p


def body(y, e, v, b, mode):
    def outer(big):
        def inner(small):
            def again(f):
                saved = combine(big, small, v, True)
                x = combine(big, f, v, mode == "new")
                return e(saved, x)
            return y(lam([P], again), v)
        return y(lam([P], inner), b)
    if mode == "raw":
        return y(lam([P], lambda big: y(lam([P], lambda f: e(big, f)), v)), b)
    return y(lam([P], outer), b)


def typed():
    n = 0
    for mode in ("raw", "old", "new"):
        ty = arrow(SIMPLE, o, o)
        test = lam([ty, E, o, o], lambda *xs: body(*xs, mode))
        assert order(ty) == 4 and order(test.ty) == 5
        for j in range(3):
            def row(b, g, p):
                y, e, v = list(variants(b, g, p))[j]
                return test(y, e, v, b)
            check_row(read(row, int(j == 2)), j != 2 or mode != "old")
            n += 1
    # Check the slot table independently on both holes.
    for a, b0, k in product(range(4), range(4), range(2)):
        def pair(b, g, p):
            vals = (K(K(b)), K(K(p)), left, right)
            x = combine(vals[a], vals[b0], p, True)
            return x(b, p) if k else x(p, b)
        check_row(read(pair, 1), m(b0, a) in (H, k+2))
        n += 1
    print('typed placement, repeat and binary slot table', n)


def miss_to_choice():
    def query(b, l, r, short):
        y = lam([SIMPLE, S], lambda c, d: c(lam([o, o], lambda z, w: d(z))))
        assert order(y.ty) == 4
        return y(lam([P], lambda f: f(l, r)), K(b) if short else I)
    for short in (True, False):
        actual = lam([o]*3, lambda b, l, r: query(b, l, r, short))
        target = lam([o]*3, lambda b, l, r: b if short else l)
        assert normal(actual) == normal(target)
    # At Y_0 any sufficient set of tests must contain D.
    c = [0, 1, *(node(0, x, y) for x, y in product((D, H), repeat=2))]
    good = []
    for bits in range(16):
        req = [a for a in range(4) if (1 << a) & bits]
        if all(value(t, (D,)) for t in c if all(value(t, (a,)) for a in req)):
            good.append(req)
    assert len(good) == 8 and all(D in req for req in good)
    assert value(node(0, H, D), (m(L, D),)) == D
    print('sufficient lists at the short call, all forcing D', len(good))


if __name__ == "__main__":
    typed()
    miss_to_choice()
    pairs()
