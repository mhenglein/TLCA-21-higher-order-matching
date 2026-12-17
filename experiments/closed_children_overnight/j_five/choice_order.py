"""Bounded controls for choice_order.md, Python 3.9+."""
from collections import Counter
from itertools import product

import first_child as fc
import paid_path as pp
from bare import const, proj
from branch_sites import D, H, L, R, trees
from replay import I, J, K, S, lam, normal, o, order, pack
from rows import P, left, right, read
from support import check_row


def get_slot(y, m, wanted, b, zs):
    """The one open expression of section 2. No tree of m is supplied."""
    def visit(path):
        selected = dict(path)

        def choose(s):
            if s in selected:
                return proj(fc.N[s], selected[s])
            if s == wanted:
                arms = zs
            else:
                arms = tuple(visit(path+((s, i),)) for i in range(fc.N[s]))
            previous = tuple(proj(n, selected[r]) if r in selected else const(n, b)
                             for r, n in enumerate(fc.N))
            return const(fc.N[s], fc.probe(y, m, previous, s, arms))
        if len(selected) == len(fc.N):
            return b
        return m(*(choose(i) for i in range(len(fc.N))))
    return visit(())


def walk_tests():
    stats = Counter()
    sample = {}
    for mode, tree in product(range(5), trees(fc.N)):
        word, _ = fc.trace(mode, tree)
        for path in fc.nodes(tree):
            prefix = word[:word.index(path)+1] if path in word else word
            for end in (D, H):
                c = fc.edit(tree, path, end)
                trace, hit = fc.trace(mode, c)
                if hit != H:
                    continue
                assert trace == prefix
                stats["hit prunings"] += 1
                way = fc.spine(trace)
                q = fc.spine(word)
                assert q[:len(way)] == way
                for depth, i in enumerate(way):
                    w = way[:depth]
                    s = fc.sub(tree, w)[0]
                    assert fc.sub(c, w)[0] == s
                    assert fc.first_choice(word, w) == fc.first_choice(trace, w) == i+1
                    stats["preserved edges"] += 1
                    if s < 2:
                        sample.setdefault((mode, s, w, i), tree)
    # Force a case where a prior reading of the same slot would be wrong.
    sample[fc.NESTED, 1, (1, 1), 1] = fc.RUN
    for (mode, s, path, i), tree in sample.items():
        def test(b, p, l, r):
            m = fc.term(tree, b, p)
            return get_slot(fc.actual(mode, b), m, s, b, (l, r))
        assert normal(lam([o]*4, test))[1] == (1+i, ())
        stats["typed open terms"] += 1

    # A late slot has no such obligation at the erased g.
    def late(b, l, r):
        tree = (0, D, (1, D, (2, D)))
        return get_slot(fc.actual(fc.LATE, b), fc.term(tree, b, b), 1, b, (l, r))
    assert normal(lam([o]*3, late))[1] == (0, ())
    return stats


def data(mode, b, g):
    d, z, y, m = pp.inputs(mode, b, g)
    if mode != "W":
        return d, z, y, m
    miss = K(b)
    y = lam([pp.C], lambda c: c(const(2, b), K(c(right, I, miss, miss)), miss, miss))
    m = lam([P, S, o, *pp.ST], lambda x, u, t, f, r, s, v: r(f(b, t)))
    return lam([S], lambda k: g(k)), z, y, m


def test_list():
    n = 0
    for form in ("given", "placed"):
        term = pp.solution(form)
        assert order(term.ty) == 5
        rows = [read(lambda b, g, _: term(b, *data(mode, b, g)), 0) for mode in pp.MODES]
        for row in rows:
            check_row(row, True)
        assert normal(pack(rows)) == normal(J)
        n += len(rows)

    for mode, want in zip("NTWEAB", (L, L, R, R, D, D)):
        for entry in (left, right, None):
            def select(b, l, r):
                _, _, y, m = data(mode, b, lam([S], lambda v: b))
                old = const(2, b) if entry is None else entry
                return y(lam(pp.ST, lambda f, *rs: m(old, I, b, const(2, f(l, r)), *rs)))
            assert normal(lam([o]*3, select))[1] == (max(0, want-1), ())
            n += 1
    return n


def d_value(original, transformed, word):
    way = fc.spine(word)
    d = 0
    for k in range(1, len(way)+1):
        before = word[:word.index(way[:k])]
        stops = {fc.point(original, w, True) for w in before if w != way[:len(w)]}
        if not all(fc.at(transformed, v) == H for v in stops):
            return d
        d = k
    return d


def tables():
    counts = Counter()
    for mode, tree in product(range(5), trees(fc.N, inside=False)):
        word, _ = fc.trace(mode, tree)
        spine = fc.spine(word)
        for w in set(word):
            old = fc.edit(tree, w, H)
            through, goal = fc.trace(mode, old)
            assert goal == H
            used = {fc.sub(tree, w[:k])[0] for k in range(len(w))}
            for other in trees(fc.N, tuple(sorted(used))):
                # The same actual tree can be a pruning of two different completions.
                extended = fc.edit(tree, w, other)
                d = d_value(tree, extended, word)
                assert len(fc.spine(through)) <= d <= len(spine)
                counts["pairs of completions"] += 1
                if d < len(spine):
                    counts["shortened"] += 1
    return counts


def ranks(q, arrows):
    assigned = [0]*q
    for _ in range(q):
        more = [i for i in range(q)
                if not assigned[i] and all(assigned[a] for a, b in arrows if b == i)]
        for i in more:
            assigned[i] = 1+max((assigned[a] for a, b in arrows if b == i), default=0)
    return tuple(assigned) if all(assigned) else None


def graph_check():
    choices = [(a, b) for a in range(4) for b in range(4) if a != b]
    tested = 0
    # All one-slot arrows on 3 classes, and the two-class cycle with a helper.
    for bits in product((False, True), repeat=6):
        arcs = [(a, b) for a, b in choices if a < 3 and b < 3]
        arcs = [arc for arc, use in zip(arcs, bits) if use]
        result = ranks(3, arcs)
        exists = any(all(level[a] < level[b] for a, b in arcs)
                     for level in product((1, 2, 3), repeat=3))
        assert (result is not None) == exists
        if result:
            assert all(result[a] < result[b] for a, b in arcs)
        tested += 1
    assert ranks(2, [(0, 0)]) is None
    assert ranks(3, [(0, 1), (0, 2), (1, 0), (1, 2)]) is None
    assert ranks(6, [(1, b) for b in range(6) if b != 1]) == (2, 1, 2, 2, 2, 2)
    return tested


def cycle():
    # Two dark T inputs are distinct because in one argument the erasure
    # starts with f, in the other it starts with b. Both columns work.
    def trial(mode, second, b, g):
        gate, _, y, _ = data("T" if mode in "01" else mode, b, g)

        def terms(t, f, r, s, v):
            if mode == "N":
                return f(r(t), s(b))
            if mode == "W":
                return r(f(b, t))
            if mode == "B":
                return g(lam([o], lambda w: f(b, w)))
            if int(mode) == second:
                return f(g(s), r(b))
            return g(lam([o], lambda w: f(w, b)))
        return gate(lam([o], lambda t: y(lam(pp.ST, lambda *fs: terms(t, *fs)))))

    for i in (0, 1):
        rows = [read(lambda b, g, _: trial(m, i, b, g), 0) for m in "01BNW"]
        for row in rows:
            check_row(row, True)
        assert normal(pack(rows)) == normal(J)
    return 10


if __name__ == "__main__":
    print("example and query checks", test_list())
    print(dict(walk_tests()))
    print(dict(tables()))
    print("graphs", graph_check(), "cyclic example rows", cycle())
