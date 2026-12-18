"""Checks for the source and counting lemmas in order-five-j.tex.

Run with Python 3.9+ and -B. No packages. A test of local proof steps.
The full order-five decision is outside its scope.
"""
from collections import Counter
from itertools import product

from branch_sites import D, H, L, R, at, trees
from path_query import S as TEST, VECTORS, family, permitted, replay, route
from replay import G, I, K, ROW, S, arrow, lam, normal, o, order
from rows import N, PAIRS, P, at as bit, left, read, right, tables
from support import check_row


def typed(term):
    hit = normal(term) == normal(ROW)
    check_row(term, hit)  # quote, finite model and separate head reduction
    return hit


def trial(level, u, f, v, keep):
    # Independently retain the source in the callback or either argument.
    def run(b, g, p):
        hit = p if level else g(I)
        a = (K(K(b)), K(K(hit if keep & 2 else b)), left, right)[f]
        z = (K(b), K(hit if keep & 4 else b), I)[v]
        return u(b, g if keep & 1 else lam([S], lambda _: b),
                 p if keep & 1 else b, a, z)
    return typed(read(run, level))


def erasures():
    inside, before = tables()
    sources = {}
    counts = Counter()
    for level, catalogue in enumerate((before, inside)):
        for t, u in catalogue.items():
            trials = {(f, v): [trial(level, u, f, v, s) for s in range(8)]
                      for f, v in PAIRS}
            dark = sum(bit(f, v) for (f, v), ok in trials.items() if ok[6])
            assert dark in inside
            if not level:
                # This identification uses order <= 3 for this particular C.
                assert t >> N == dark
            for (f, v), ok in trials.items():
                counts['tuples'] += 1
                assert ok[7] == bool(t & bit(f, v))
                assert ok[6] == (ok[7] and not ok[1])
                if not ok[7]:
                    assert not any(ok)
                    continue
                counts['hits'] += 1
                pos, = [i for i in (1, 2, 4) if ok[i]]
                assert all(answer == bool(i & pos) for i, answer in enumerate(ok))
                key = dark, D if f == H else f, D if v == H else v
                assert sources.setdefault(key, pos) == pos
    assert set(sources.values()) == {1, 2, 4}
    counts['dark tuples on hits'] = len(sources)
    return counts


def boundary():
    # Same inside value of y and same shift of h, different needed quiet tests.
    y0 = lam([G], lambda h: h(I))
    y1 = lam([G], lambda h: h(K(h(I))))
    assert order(y0.ty) == order(y1.ty) == 4
    for y, answers in ((y0, (True, True)), (y1, (False, True))):
        for i, answer in enumerate(answers):
            check_row(read(lambda b, g, p: y(g if not i else lam([S], lambda s: g(I))), 0),
                      answer)
    for v, answer in ((I, True), (None, False)):
        check_row(read(lambda b, g, p: g(v if v is not None else K(b)), 0), answer)
    return y0, y1


def leaves(tree, path=()):
    if tree == D:
        yield path
    else:
        for i in (L, R):
            yield from leaves(tree[i-1], path + ((tree[0], i),))


def render(tree, args, a, b, path):
    if path == ():
        assert tree == D
        return a
    if tree == D:
        return b
    def branch(i):
        tail = path[1:] if path and path[0] == (tree[0], i) else None
        return render(tree[i-1], args, a, b, tail)
    return args[tree[0]](branch(L), branch(R))


def common_leaf():
    # For Z of type P -> P -> P -> S -> o the outside context calls it twice.
    # The second written use can supply the hit after a first visit elsewhere.
    def context(y, z):
        return y(lam([S], lambda v: z(left, K(K(z(right, left, right, v))), right, v)))

    def run(tree, path, y, marker):
        def instance(b, g, p):
            def body(x, u, s, v):
                a = (p, g(v), g(I))[marker]
                return render(tree, (x, u, s), a, b, path)
            return context(y, lam([P, P, P, S], body))
        return typed(read(instance, int(marker == 0)))

    y0, y1 = boundary()
    hole = arrow(P, P, P, S, o)
    assert order(arrow(y0.ty, hole, o)) == 5
    counts = Counter()
    for tree in trees((2, 2, 2), inside=False):
        # Calculate the selected address separately by first-order evaluation.
        def choose(t, outer, path=()):
            if t == D:
                return path
            if outer and t[0] == 1:
                return choose(tree, False)
            i = ((L, D, R) if outer else (R, L, R))[t[0]]
            return choose(t[i-1], outer, path + ((t[0], i),))
        goal = choose(tree, True)
        counts['trees'] += 1
        if goal and goal[0] == (0, R):
            counts['later arm'] += 1
        for path in leaves(tree):
            counts['leaves'] += 1
            for y in (y0, y1):
                for marker in (0, 1, 2):
                    hit = run(tree, path, y, marker)
                    assert hit == (path == goal and (y is y0 or marker != 1))
                    counts['typed'] += 1
    assert counts['later arm'] > 0
    return counts


def extension(a, b):
    return a == D or (b != D and a[0] == b[0] and
                      all(extension(x, y) for x, y in zip(a[1:], b[1:])))


def check_replay():
    # Evaluate the full inside order, without presuming the tree-extension lemma.
    from path_query import to_leaf
    data = trees((2, 2, 2), inside=False)
    masks = {t: sum(1 << i for i, v in enumerate(VECTORS) if at(t, v) == H)
             for t in data}
    assert len(set(masks.values())) == len(data)
    counts = Counter()
    valid = {}
    for a in data:
        valid[a] = [(v, to_leaf(a, v) if H not in v else None) for v in VECTORS
                    if at(a, v) == H or (H not in v and to_leaf(a, v) is not None)]
    paths = set()
    for a, m in masks.items():
        addresses = set()
        active, inside = family(a)
        for x in inside:
            addresses.add(route(a, x))
        for x, label, quiet in active:
            assert replay(route(a, x), quiet, (11, 12, 13)) == 10 + label
            counts['specialized'] += 1
        for t, n in masks.items():
            assert extension(a, t) == (m & n == m)
            if m & n != m:
                continue
            counts['ordered'] += 1
            for address in addresses:
                paths.add(address)
                # All later inherited assignments. Quiet choices that differ
                # off the path to one leaf must still name the same hole.
                selected = {}
                for v, leaf in valid[t]:
                    answer = replay(address, v, (11, 12, 13))
                    assert answer in (H, 11, 12, 13)
                    counts['retained'] += 1
                    if leaf is not None:
                        assert answer != H
                        assert selected.setdefault(leaf, answer) == answer
                        if v[TEST] == D:
                            counts['guarded'] += 1

    # For any subfamily without a miss on replay, a column with no miss
    # must be unanimous. Even the largest such subfamily has one reply.
    # Enumerate possible sets of rows by intersections of column conditions.
    # At a column either allow all values and check a miss occurs, or force
    # one common projection. This covers all nonempty blocked subfamilies.
    for address in paths:
        saved = {v: replay(address, v, (11, 12, 13)) for v in VECTORS
                 if replay(address, v, permitted(0)) == H}
        for specification in product((None, L, R), repeat=3):
            rows = [v for v in saved if all(i is None or i == j
                                           for i, j in zip(specification, v))]
            if not rows or any(i is None and all(v[k] != D for v in rows)
                               for k, i in enumerate(specification)):
                continue
            assert len({saved[v] for v in rows}) == 1 and saved[rows[0]] != H
            counts['unanimous'] += 1
    assert counts['guarded'] and counts['unanimous']
    return counts


def refinements():
    # Relaxed count for r=3. A record can separate any two active classes
    # not already separated on a superset. It may merge its three labels
    # into two while retaining that separation. Forgetting other class
    # losses only increases the possibilities.
    from functools import lru_cache
    r = 3
    sets = [i for i in range(1, 1 << r) if i & (i-1)]

    def maximum(choices):
        cuts = []
        for c in choices:
            for i in range(1, c):
                if i & c != i or i > (c ^ i):
                    continue
                pairs = sum(1 << (j*r+k) for j in range(r) for k in range(j+1, r)
                            if (c >> j) & (c >> k) & 1
                            and ((i >> j) ^ (i >> k)) & 1)
                cuts.append((c, pairs))

        @lru_cache(None)
        def run(taken):
            future = [0]
            for c, pairs in cuts:
                if pairs & ~taken[choices.index(c)]:
                    newer = tuple(p | pairs if j & c == j else p
                                  for p, j in zip(taken, choices))
                    future.append(1 + run(newer))
            return max(future)
        return run((0,) * len(choices))

    # All subsets for an antichain, terminal segments for a chain.
    assert maximum(sets) == 5
    assert maximum([6, 7]) == 3


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    print('erasures', dict(erasures()))
    print('common leaf', dict(common_leaf()))
    print('replay', dict(check_replay()))
    refinements()
    print('three classes, charges in relaxed count: antichain 5, chain 3')
