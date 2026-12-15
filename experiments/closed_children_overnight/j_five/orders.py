"""Checks for orders.md. Standard library, Python 3.9+."""
from itertools import permutations, product
from functools import lru_cache

from one import B, T, H, covers, run
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, left, read, right
from triangle import C, PAIRS, paths, printed, row


def records(word, good, n):
    for j, d in enumerate(word):
        yield tuple(H if i == d else T if i in word[:j] else B
                    for i in range(n)) + (B,)
    if good:
        yield tuple(T if i in word else B for i in range(n)) + (H,)


def templates():
    # Original gates a,b, two sites each, possibly repeated by the globals.
    # Use the three inputs as independent readings of the same sites.
    source = [0, 1, 0, 1]
    patterns = [(0, 1, 0, 2, 3), (3, 2, 1, 0, 2), (2, 0, 3, 3, 0),
                (1, 0, 1, 3), (3, 0, 0, 3), (0, 2), (3,), ()]
    samples = kept = rows = probes = 0
    for words in product(patterns, repeat=3):
        global_keep = set()
        for word in words:
            seen = set()
            for i in word:
                x = source[i]
                if x not in seen:
                    global_keep.add(i)
                    seen.add(x)
        assert len(global_keep) <= 2 * len(words)
        sites = sorted(global_keep)
        samples += 1
        kept += len(sites)
        for word in words:
            full = tuple(source[i] for i in word)
            short = tuple(sites.index(i) for i in word if i in global_keep)
            track = tuple(dict.fromkeys(short))
            for end in (B, T, H):  # b, h, p
                exact = list(records(track, end != B, len(sites)))
                for test in exact:
                    assert run(short, test, test[-1] if end == T else end) == H
                    probes += 1
                base = H if end == T else end
                for old in product(range(3), repeat=2):
                    actual = tuple(old[source[i]] for i in sites)+(H,)
                    assert run(full, old, base) == run(short, actual, base)
                    if run(full, old, base) == H:
                        assert any(covers(actual, r) for r in exact)
                        rows += 1
    print('templates', samples, 'retained sites', kept,
          'template tests', probes, 'associated old rows', rows)


def leaf(i, tracks, before):
    return (('leaf', tracks, before), (), i)


def fork(a, b, mask):
    return (('fork', mask), (a, b), None)


def leaves(tree, t):
    label, kids, i = tree
    if not kids:
        return (i,) if label[1] & 1 << t else ()
    x, y = kids
    if label[1] & 1 << t:
        x, y = y, x
    return leaves(x, t)+leaves(y, t)


@lru_cache(None)
def fit(x, y):
    if x[0] == y[0]:
        if not x[1]:
            return ((y[2], x[2]),)
        images = [fit(i, j) for i, j in zip(x[1], y[1])]
        if None not in images:
            return sum(images, ())
    for c in y[1]:
        z = fit(x, c)
        if z is not None:
            return z
    return None


def check_fit(x, y, m, n):
    inject = fit(x, y)
    if inject is None:
        return 0
    ren = dict(inject)
    assert len(ren) == m and sorted(ren.values()) == list(range(m))
    tested = 0
    for t in range(3):
        u, v = leaves(x, t), leaves(y, t)
        assert tuple(ren[i] for i in v if i in ren) == u
        for good in (False, True):
            if not good and not u:
                continue
            for r in records(u, good, m):
                actual = tuple(r[ren[i]] if i in ren else T
                               for i in range(n)) + (r[-1],)
                assert any(covers(actual, test) for test in records(v, good, n))
                tested += 1
    return tested


def check_trees():
    small = []
    for tracks, mask in product((1, 3, 5, 7), range(4)):
        a = leaf(0, tracks, (B, T))
        b = leaf(1, 6, (T, T))
        small.append(fork(a, b, mask))
    larger = []
    for x in small:
        a, b = x[1]
        for cut in range(3):
            c = leaf(2, 7, (T, B))
            for mask in range(8):
                larger.append([fork(fork(c, a, mask), b, x[0][1]),
                               fork(a, fork(c, b, mask), x[0][1]),
                               fork(x, c, mask)][cut])
    tested = [check_fit(x, y, 2, 3) for x, y in product(small, larger)]
    assert sum(bool(v) for v in tested) == len(larger)
    ab = fork(leaf(0, 7, (T,)), leaf(1, 3, (T,)), 2)
    assert leaves(ab, 0) == (0, 1) and leaves(ab, 1) == (1, 0)
    print('tree pairs', len(tested), 'embeddings', sum(bool(v) for v in tested),
          'domination probes', sum(tested))


def comb(k):
    def site(i):
        return leaf(i, sum(1 << t for t in PAIRS[i % 3]), (T,))
    z = site(k-1)
    for i in reversed(range(k-1)):
        z = fork(site(i), z, 0)
    assert [leaves(z, t) for t in range(3)] == paths(k)
    return z


def periodic():
    count = cases = products = 0
    for m, n in [(3, 6), (4, 10), (5, 8), (6, 12)]:
        a, b = comb(m), comb(n)
        assert check_fit(a, b, m, n) and fit(b, a) is None
        ren = dict(fit(a, b))
        ans = printed(n, False)
        assert order(ans.ty) == 5 and order(J.ty) == 4
        op = lam([S, o], lambda f, z: f(z))

        def trial(t, values):
            def body(b, g, p):
                def supplied(c):
                    if t is None:
                        return g(lam([o], lambda x: c(left, left, left, x)))
                    return c(*(left if t in pair else right for pair in PAIRS), b)
                y = lam([C], supplied)
                actual = [[K(b), K(p), I][u] for u in values]
                return ans(y, op, *(actual[ren[i]] if i in ren else I
                                     for i in range(n)))
            return read(body, int(t is not None))
        q = trial(None, [T]*m)
        check_row(q, True)
        count += 1
        for t, w in enumerate(paths(m)):
            for j, i in enumerate(w):
                v = row(m, w, i)
                r = trial(t, v)
                check_row(r, True)
                damaged = [B if u == H else u for u in v]
                check_row(trial(t, damaged), False)
                count += 2
                if not j:
                    assert normal(pack([q, r])) == normal(J)
                    products += 1
            cases += 1
    print('periodic deletions', cases, 'track checks, typed', count,
          'products', products)


def tags():
    # Full closure for the two unary arguments in the permutation example.
    # A body is a word over distinct syntax tags ending in b,p or its input.
    names = 'rgb'
    trees = [(p, end) for k in range(4) for p in permutations(names, k)
             for end in (B, H, T)]
    cases = 0
    for (p, e), (q, f) in product(trees, repeat=2):
        if set(p) & set(q) or set(p+q) != set(names):
            continue
        for first, last, tail in [(p, q, e), (q, p, f)]:
            word = first + (last if tail == T else ())
            positions = [int(i in p) for i in word]
            assert positions == sorted(positions) or positions == sorted(positions, reverse=True)
            cases += 1
    fn = arrow(S, S, o)
    for flip in [False, True]:
        op = lam([o, S, S], lambda b, a, c: c(a(b)) if flip else a(c(b)))
        rev = lam([o, S, S], lambda b, a, c: op(b, c, a))
        assert normal(op) != normal(rev)
        assert order(fn) == 3
    cs = arrow(S, o)
    rty = arrow(cs, S, o)
    r = lam([cs, S], lambda c, d: c(d))
    assert order(rty) == 4 and order(arrow(rty, o)) == 5
    def read_tags(b, red, blue, green):
        return r(lam([S], lambda f: red(f(green(b)))),
                 lam([o], lambda z: blue(z)))
    assert normal(lam([o, S, S, S], read_tags)) == normal(
        lam([o, S, S, S], lambda b, r, u, g: r(u(g(b)))))
    print('two-argument block cases', cases, 'and open tag readings')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    templates()
    check_trees()
    tags()
    periodic()
