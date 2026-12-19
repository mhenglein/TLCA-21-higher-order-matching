"""Local comparison at the last phase of the proposed bound at J.

Run with -B and Python 3.9+. The two physical examples use word tables.
The other displays only test the order implication and its hypotheses.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, factorial
from random import Random
from sys import argv

import phase_blocks as keys
import return_blocks as turn
from one_count import later_copies
from type_tower import bounds, parse

LEVELS = (256, 16, 4, 8, 24, 4, 40, 32)


def count(k, r):
    """Allow each exact subset of visible coordinates once per bucket."""
    if k < 0 or r < 1:
        raise ValueError("k >= 0 and r >= 1 required")
    d = [1, 1]
    for n in range(2, k+1):
        d.append(n*r*sum(comb(n-1, j)*v for j, v in enumerate(d)))
        assert d[n] <= factorial(n)*(2*r)**(n-1)
    return d[k]


def show(t):
    order, size, _, _, x = bounds(parse(t))
    print("unknown order", order, "size", size)
    print(f"proposed bound at J: t_{sum(LEVELS)}({x})")
    print("t_0(x)=x, t_(i+1)(x)=2^t_i(x)")


def options(full, raw, leaf, rows):
    """One group visible on all original tracks. A copy may lose readings.

    full[i] and raw[i] are lists of old labels and (label, physical call).
    leaf[i][x] is the original leaf of x on reader i. rows includes copies
    not read by any of these readers.
    """
    k = len(full)
    names = full[0]
    assert names and all(set(word) == set(names) for word in full)
    assert all(len(set(p)) == len(p) for p in raw)
    rank = [{x: j for j, x in enumerate(p)} for p in full]
    pos = [{a: j for j, a in enumerate(p)} for p in raw]
    ends, occupants, early = [], defaultdict(set), defaultdict(set)
    for i, p in enumerate(raw):
        first = list(dict.fromkeys(x for x, _ in p))
        assert first == full[i]
        labels = [leaf[i][x] for x in first]
        # No region contains another region between two of its positions.
        assert all(labels.count(b) == len(labels)-labels[::-1].index(b)-labels.index(b)
                   for b in set(labels))
        end = {}
        for j, (x, _) in reversed(list(enumerate(p))):
            # Reversing and overwriting gives each old label's first.
            end[x] = j
        cut = {}
        for x in first:
            b = leaf[i][x]
            occupants[b].add(x)
            cut[b] = end[x]
        ends.append(cut)
        for j, a in enumerate(p):
            b = leaf[i][a[0]]
            if j <= cut[b]:
                early[a].add(b)
    if any(len(bs) > 1 for bs in early.values()):
        return "two early leaves", None
    minimum = [x for x in names if not any(
        all(m[z] < m[x] for m in rank) for z in names)]
    layout = {x: {s[x] for s in leaf} for x in names}
    for x in minimum:
        if len(layout[x]) == 1 and occupants[leaf[0][x]] != {x}:
            return "isolation needed", None

    bins = defaultdict(list)
    stats = Counter()
    for a in rows:
        x = a[0]
        lost = [i for i, p in enumerate(pos) if a not in p]
        w = x
        if lost:
            case, i = "lost", lost[0]
        elif len(layout[x]) > 1:
            case = "mixed"
            i = next(i for i in range(k) if pos[i][a] > ends[i][leaf[i][x]])
        elif occupants[leaf[0][x]] == {x}:
            case, i = "alone", 0
        else:
            case = "earlier"
            w = next(z for z in minimum if all(m[z] < m[x] for m in rank))
            i = next(i for i in range(k) if leaf[i][w] != leaf[i][x])
        b = leaf[i][w]
        cut = ends[i][b]
        assert min(j for j, y in enumerate(raw[i]) if y[0] == w) <= cut
        assert a not in pos[i] or cut <= pos[i][a]
        assert all(m[w] <= m[x] for m in rank)
        bins[i, b].append((a, w))
        stats[case] += 1
    assert len(bins) <= k*len(occupants)
    return bins, stats


def comparisons(full, raw, leaf, rows, rng, totals):
    bins, stats = options(full, raw, leaf, rows)
    if stats is None:
        return bins
    totals.update(stats)
    totals["groups"] += 1
    # Make a further change with different physical copies winning on
    # different pieces. It does not respect the old leaf boundaries.
    after = [later_copies(seq, rng) for seq in raw]
    positions, first, family = [], [], []
    for p in after:
        positions.append({a: j for j, a in enumerate(p)})
        f, g = {}, {}
        for j, a in enumerate(p):
            f.setdefault(a[:-1], j)
            g.setdefault(a[0], j)
        first.append(f)
        family.append(g)
    for (i, _), values in bins.items():
        for a, _ in values:
            for last in range(2):
                y = (*a, last)
                visible = [j for j, p in enumerate(positions) if y in p]
                choices = 0
                for u, w in values:
                    if not all(u in first[j] and first[j][u] <= positions[j][y]
                               for j in visible if j != i):
                        continue
                    choices += 1
                    # Directly check all remaining physical coordinates,
                    # without using the thresholds or the old regions.
                    assert all(family[j][w] <= positions[j][y] for j in visible)
                    if i in visible and family[i][u[0]] > positions[i][y]:
                        totals["switches needed"] += 1
                    if u[0] != a[0] and visible:
                        totals["distinct"] += 1
                assert choices
                totals["comparisons"] += choices
    return "ok"


def physical_groups(original, physical, assigned, rng, totals):
    seen = tuple(original)
    for k in range(2, len(seen)+1):
        for readers in combinations(seen, k):
            shared = set.intersection(*(set(original[w]) for w in readers))
            if not shared:
                continue
            full = [[x for x in original[w] if x in shared] for w in readers]
            raw = [[a for a in physical[w] if a[0] in shared] for w in readers]
            leaf = [assigned[w] for w in readers]
            rows = sorted({a for p in physical.values() for a in p if a[0] in shared},
                          key=repr)
            response = comparisons(full, raw, leaf, rows, rng, totals)
            assert response != "two early leaves"
            totals["raw displays"] += 1
            if response == "isolation needed":
                # Retest the comparison on these very same physical positions,
                # separating mark names inside each portion. This is only
                # a test of the last comparison, not a new repetition claim.
                totals["isolation missing"] += 1
                finer = [{x: (s[x], x) for x in shared} for s in leaf]
                assert comparisons(full, raw, finer, rows, rng, totals) == "ok"
                totals["retested"] += 1


def key_example(m, rng, totals):
    request = keys.demand(m, rng)
    _, words, _, _ = keys.physical(m, request, 47)
    original = {w: [x for x in p if x[0] in ("mark", "debt")]
                for w, p in keys.logical(m, request).items()}
    copies = {w: [((x[0], x[2]), x[1]) for x in p if x[0] in ("mark", "debt")]
              for w, p in words.items()}
    for coarse in (False, True):
        def location(w, x):
            if w == "e":
                return "exterior"
            t, j = x
            h = j if t == "mark" else next(h for h in keys.KEYS if j in keys.children(w, h))
            return h if coarse else (h, x)
        assigned = {w: {x: location(w, x) for x in p} for w, p in original.items()}
        physical_groups(original, copies, assigned, rng, totals)


def turn_example(m, rng, totals):
    words, _ = turn.build(m)
    solo = turn.single()
    ids = set("ACNQ")
    full = {w: [x for x in p if x in ids] for w, p in solo.items()}
    copies = {w: [(a[1], a[0]) for a in p if a[1] in ids] for w, p in words.items()}
    def location(w, x):
        if w == "e":
            return "exterior"
        s = solo[w]
        if s.index(x) < s.index("d" if w == "t" else "z"):
            return "left"
        return "right" if s.index(x) > s.index("Q") else ("middle", x)
    assigned = {w: {x: location(w, x) for x in p} for w, p in full.items()}
    physical_groups(full, copies, assigned, rng, totals)


def controls(rng, totals):
    full = [list("abc"), list("cba")]
    raw = [[(x, 0) for x in p] for p in full]
    leaves = [{x: i for x in p} for i, p in enumerate(full)]
    assert options(full, raw, leaves, raw[0])[0] == "two early leaves"
    assert options(full, raw, [leaves[0]]*2, raw[0])[0] == "isolation needed"
    # The same letters in two complete copies with opposite priorities.
    extra = [[(x, h) for h in (i, 1-i) for x in p] for i, p in enumerate(full)]
    assert comparisons(full, extra, leaves, extra[0], rng, totals) == "ok"
    # x precedes the opaque leaf {y,z}. On the second track y beats z.
    # Only its replacement x can also beat z on the first.
    full = [list("xzy"), list("xyz")]
    raw = [[(x, 0) for x in p] for p in full]
    leaves = [{"x": 0, "y": 1, "z": 1}]*2
    assert comparisons(full, raw, leaves, raw[0], rng, totals) == "ok"
    assert totals["switches needed"]


def synthetic(k, rng, totals):
    # s is isolated. The mixed and the final opaque rows can occur in
    # either internal order. All wholly final rows have a predecessor.
    full, raw, leaf = [], [], []
    for i in range(k):
        p = rng.sample(list("abcd"), 4)
        p.insert(0 if i == 0 else 4, "s")
        p.extend(rng.sample(list("xyz"), 3))
        loc = {x: i % 2 for x in "abcd"}
        loc.update({"s": 2, "x": 3, "y": 3, "z": 3})
        order = list(dict.fromkeys(loc[x] for x in p))
        parts = [(x, c) for b in order
                 for c in [b] + rng.sample([j for j in range(4) if j != b], 3)
                 if b != 3 or c == b or rng.randrange(2)
                 for x in p if loc[x] == b]
        full.append(p)
        raw.append(parts)
        leaf.append(loc)
    rows = [(x, h) for x in full[0] for h in range(4)]
    assert comparisons(full, raw, leaf, rows, rng, totals) == "ok"


def test():
    assert sum(LEVELS) == 384
    for r in range(1, 25):
        assert count(2, r) == 4*r and count(3, r) == 3*r*(3+4*r)
        assert count(18, r) > 0
    rng, totals = Random(416), Counter()
    controls(rng, totals)
    for m in (1, 2, 3, 5):
        key_example(m, rng, totals)
        turn_example(m, rng, totals)
    for k in range(2, 6):
        for _ in range(32):
            synthetic(k, rng, totals)
    assert all(totals[x] for x in ("mixed", "lost", "alone", "earlier", "distinct"))
    assert totals["raw displays"] == 252
    assert totals["isolation missing"] == totals["retested"] == 48
    assert totals["groups"] == totals["raw displays"] + 2 + 128
    print("two shortcuts rejected,", dict(sorted(totals.items())))
    print("24 count checks through k=18, levels", sum(LEVELS))


if __name__ == "__main__":
    if len(argv) > 1:
        show(" ".join(argv[1:]))
    else:
        test()
