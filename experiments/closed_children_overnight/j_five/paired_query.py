"""Controls for the two-vector query in §26. Python 3.9+, no packages.

Compare symbolic tree extensions with the direct order of all inside tests.
Use the two actual four-slot supplies in address_budget.py for typed checks.
The abstract blocked lists below need not come from an actual solution.
"""
from collections import Counter
from itertools import combinations, product

from address_budget import FOUR, child4, k, supply4
from branch_sites import D, H, L, at, trees
from replay import S, lam, o
from rows import check_row, read
from terminal import operation


def outcome(tree, values):
    """Keep a literal b leaf separate from a miss at a slot."""
    while tree:
        v = values[tree[0]]
        if v in (D, H):
            return v
        tree = tree[v-1]
    return None


def extension(lower, upper):
    return not lower or bool(upper and lower[0] == upper[0] and
                             all(extension(x, y) for x, y in zip(lower[1:], upper[1:])))


def chained():
    shapes = trees((2, 2, 1), inside=False)
    vs = list(product(range(4), range(4), range(3)))
    hits = {t: {x for x in vs if at(t, x) == H} for t in shapes}
    stats = Counter()
    for hi in shapes:
        pairs = [(x, y) for x, y in product(vs, repeat=2)
                 if (x in hits[hi] or y in hits[hi]) and D not in (
                     outcome(hi, x), outcome(hi, y))]
        for lo in shapes:
            assert extension(lo, hi) == (hits[lo] <= hits[hi])
            if not hits[lo] <= hits[hi]:
                continue
            stats['ordered'] += 1
            for x, y in pairs:
                old = [outcome(t, v) for t in (lo, hi) for v in (x, y)]
                assert next(r for r in old if r is not None) == H
                stats['passes'] += 1
                stats['use upper tree'] += old[:2] == [None, None]
    print('chain tests', dict(stats))


def blocked():
    # First disagreement on a binary root. Each side is a word of
    # two unary slots. The two blocks have independent assignments.
    sides = [(), (0,), (1,), (0, 1), (1, 0)]
    classes = list(product(sides, repeat=2))

    def paths(path):
        for i in range(len(path)+1):
            v = [D, D]
            for s in path[:i]:
                v[s] = L
            if i < len(path):
                v[path[i]] = H
            yield tuple(v), H in v

    # Keep both blocks of every row. Class order by direct truth sets.
    vals = list(product(range(3), repeat=2))
    def trace(w, v):
        return next((v[s] for s in w if v[s] != L), D)
    cover = {p: {(j, v) for j in range(2) for v in vals if trace(p[j], v) == H}
             for p in classes}
    records = [(p, f+g, (a, b)) for p in classes
               for (f, a), (g, b) in product(*map(paths, p)) if a or b]
    stats = Counter()
    for rows in combinations(records, 3):
        data, bits, statuses = zip(*rows)
        if len(set(data)) < 2 or any(D not in col and set(col) != {L}
                                     for col in zip(*bits)):
            continue
        # A next-head test on either side: give the selected slots their
        # projections and each other slot its own distinct ground name.
        def splits(j, chosen):
            out = {next((s for s in p[j] if s not in chosen), None) for p in data}
            return None not in out and len(out) > 1
        if any(splits(j, s) for j in range(2) for s in ((), (0,), (1,))):
            continue
        stats['blocked'] += 1
        mins = {p for p in data if not any(cover[q] < cover[p] for q in data)}
        left, right = ({p for p in mins if not any(r[j] for q, r in zip(data, statuses)
                                                    if q == p)} for j in range(2))
        assert left and right and left.isdisjoint(right)
        stats['nonminimal present'] += bool(set(data)-mins)
    assert stats['nonminimal present']
    print('relaxed three-row tests', dict(stats))


def actual():
    # The chain construction needs neither the probe nor the saved
    # answer as a parameter. Run through both readings of each tree.
    def concatenate(*slots):
        def b_tree(base, args):
            f, r, t, u = args
            return f(base, u(base, base))

        def a_tree(base, args):
            f, r, t, u = args
            return f(r(t(base, base), base), u(base, base))

        def term(b):
            x = b
            for tree in (a_tree, b_tree):
                for args in (slots[4:], slots[:4]):
                    x = tree(x, args)
            return x
        return term

    stats = Counter()
    for first, variant in product((False, True), repeat=2):
        op = operation(FOUR, fresh=False, queries='pair', label=(0, 1) if first else None)
        for choice in ('chain', 'saved', 'fresh'):
            def test(b, g, p):
                h = supply4(first, b, lam([S], lambda _: b), variant)
                m = child4(supply4(first, b, g, variant), b)
                a = child4(h, b)
                def answer(*slots):
                    if choice == 'chain':
                        return concatenate(*slots)(b)
                    return a(*(slots[:4] if choice == 'saved' else slots[4:]))
                q = lam(FOUR*2, answer)
                return op(b, h, a if first else m, a, m, *([q]*8))
            row = read(test, 0)
            want = (not (first and variant) if choice == 'chain'
                    else choice == ('saved' if first else 'fresh'))
            check_row(row, want)
            stats[choice, want] += 1
    print('typed responses', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    actual()
    chained()
    blocked()
