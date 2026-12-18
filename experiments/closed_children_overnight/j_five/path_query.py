"""Small checks for path_query.md. Standard library, Python 3.9+."""
from collections import Counter
from itertools import combinations, product

from branch_sites import D, H, L, R, at, trees
from bare import const, proj
from replay import lam, o, order
from rows import P, read
from support import check_row

# x is older, r and s are bound by this call. A test of s can ask
# about only one of its positions. Its F always misses at s itself.
X, U, S = range(3)
OUT = 1
QUIET = (D, L, R)
ALL = (D, H, L, R)
HOLES = (OUT, L, R)
VECTORS = tuple(product(ALL, repeat=3))


def to_leaf(tree, assignment):
    """A quiet path to a leaf. We may place g I there before erasure."""
    path = []
    while isinstance(tree, tuple):
        v = tree[0]
        i = assignment[v]
        if i not in (L, R):
            return None
        path.append((v, i))
        tree = tree[i-1]
    return tuple(path)


def to_s(tree, x):
    """Addresses after specializing x and reducing repeated choices."""
    def walk(t, i):
        if isinstance(t, tuple):
            v = t[0]
            if v == X:
                if x >= L:
                    yield from walk(t[x-1], i)
            elif v == S:
                yield (x, i, D)
            elif i >= L:
                yield from walk(t[i-1], i)
            else:
                for j in (L, R):
                    yield from walk(t[j-1], j)
    yield from walk(tree, D)


def route(tree, columns):
    """Read the unreduced tree to the first s including older reads."""
    seq = {}
    while tree[0] != S:
        v = tree[0]
        assert columns[v] >= L
        seq[v] = columns[v]
        tree = tree[columns[v]-1]
    return tuple(seq.items())


def replay(path, values, names):
    for v, j in path:
        i = values[v]
        if i < L:
            return i
        if i != j:
            return names[OUT-1]
    i = values[S]
    return i if i < L else names[i-1]


def blocked(cols):
    # Global template is common to all inputs in each such call.
    return all(D in c or min(c) == max(c) >= L for c in zip(*cols))


def permitted(label):
    return tuple(int(not label or label == j) for j in HOLES)


def family(tree):
    before, ordinary = [], []
    for x in ALL:
        for columns in to_s(tree, x):
            ordinary.append(columns)
            if x == H:
                continue
            for r, s in product(QUIET, repeat=2):
                a = x, r, s
                path = to_leaf(tree, a)
                if path is not None:
                    # Determine the label from the outcome of the quiet
                    # path, independently of the common-path extraction.
                    good = (S, s) in path and (columns[U] == D or
                                                (U, columns[U]) in path)
                    label = s if good else OUT
                    before.append((columns, label, a))
    return before, ordinary


def audit():
    counts = Counter()
    cases = set()
    for t in trees((2, 2, 2), inside=False):
        counts['trees'] += 1
        before, ordinary = family(t)
        for first, second in combinations(before, 2):
            if first[1] == second[1]:
                continue
            base = [col+permitted(k) for col, k, _ in (first, second)]
            for other in [None]+ordinary:
                cols = base if other is None else base+[other+permitted(0)]
                counts['families'] += 1
                if not blocked(cols):
                    counts['separable'] += 1
                    continue
                paths = {route(t, c) for c in cols}
                assert len(paths) == 1
                path, = paths
                counts['blocked'] += 1
                for _, label, a in (first, second):
                    assert replay(path, a, permitted(label)) == H
                    assert replay(path, a, (11, 12, 13)) == label+10
                    counts['quiet'] += 1
                    if a[S] == D:
                        counts['guarded misses'] += 1
                cases.add((t, path))

    # Try all descendants of a represented index. Include both continuing
    # quiet assignments and arbitrary old inside positives.
    for t, path in cases:
        for a in VECTORS:
            if at(t, a) == H:
                counts['old hits'] += 1
            elif H not in a and to_leaf(t, a) is not None:
                counts['later shifts'] += 1
            else:
                if replay(path, a, permitted(0)) == D:
                    counts['unjustified misses'] += 1
                continue
            assert replay(path, a, permitted(0)) == H
    assert all(counts[k] for k in ('old hits', 'later shifts', 'blocked',
                                   'separable', 'guarded misses', 'unjustified misses'))
    return counts


def displayed():
    # Read x first and r second. Return out past any earlier mismatch.
    def make(x, r, s, out, z, w):
        return x(r(out, s(z, w)), out)
    term = lam([P, P, P, o, o, o], make)
    assert order(term.ty) == 3
    path = ((X, L), (U, R))
    tests = 0
    for vals in VECTORS:
        for label in (0, OUT, L, R):
            def check(b, g, p):
                table = [const(2, b), const(2, p), proj(2, 0), proj(2, 1)]
                return term(*(table[i] for i in vals),
                            *(p if i else b for i in permitted(label)))
            check_row(read(check, 1), replay(path, vals, permitted(label)) == H)
            tests += 1
    assert replay(path, (L, L, D), permitted(OUT)) == H
    assert replay(path, (L, R, D), permitted(OUT)) == D

    # One actual address query. In r (s b b) (s b b), F at r
    # distinguishes the two occurrences of s. L on the active path
    # requires R at s, the other position has label out.
    q = lam([P, P, o, o, o], lambda r, s, out, left, right: r(right, out))
    for r, label in ((L, R), (R, OUT)):
        for actual_s in ALL:
            def check(b, g, p):
                table = [const(2, b), const(2, p), proj(2, 0), proj(2, 1)]
                return q(table[r], table[actual_s],
                         *(p if i else b for i in permitted(label)))
            check_row(read(check, 1), True)
            tests += 1
    # Contracted repeats, including a repeated r before reaching s.
    raw = (X, (U, D, (X, (U, D, (S, D, D)), D)), D)
    cols = list(to_s(raw, L))
    assert cols == [(L, R, D)] and route(raw, cols[0]) == path
    assert at(raw, (L, L, D)) == D   # erased leaf, before can give g I
    assert at(raw, (L, R, H)) == H
    return tests


if __name__ == '__main__':
    print('common paths and replay', dict(audit()))
    print('typed checks', displayed())
