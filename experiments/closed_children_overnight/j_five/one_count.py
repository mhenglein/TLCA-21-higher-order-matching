"""Checks of the last-phase comparison argument and fixed-height bookkeeping.

No arguments runs the checks. A simple type prints the proposed bound at J.
Standard library only, Python 3.9+. Does not certify the forest supply.
"""
from collections import Counter
from itertools import product
from random import Random
from sys import argv

from type_tower import bounds, parse, types

LEVELS = (256, 16, 4, 8, 64, 24, 4, 40, 32)
HEIGHT = 512


def show(t):
    order, size, _, _, x = bounds(parse(t))
    print("unknown order", order, "size", size)
    print(f"proposed bound at J: t_{HEIGHT}({x})")
    print("t_0(x)=x, t_(i+1)(x)=2^t_i(x)")


def price(k, r, c):
    if k < 0 or r < 1 or c < 1:
        raise ValueError("k >= 0, r and c positive")
    d = 1
    for i in range(2, k+1):
        v = (1 << i)*d
        central, mixed, omitted = c+1, r*v, (1 << i)*v
        exact = r**i * max(central, mixed, omitted)
        d = (1+r)**(i+2) * (c+2+(1 << (2*i+2))*d)
        assert d >= exact
    return d


def accounting():
    assert sum(LEVELS) == 448 <= HEIGHT
    counts = 0
    for k, r, c in product(range(2, 9), range(1, 25), [1, 2, 8, 257]):
        assert price(k, r, c) >= 1
        counts += 1
    for b in [64, 65, 67, 100, 256, 1000]:
        z = b
        top = z + z*z
        signatures = b*(1+z)**b
        per_step = 3+(2*b+1)*(b+3)
        # Smaller powers than the coarse b^64 envelope.
        assert top <= z**3 and signatures <= z**(3*b) and per_step <= b**6
        assert z + (signatures+1)*b**6 <= z**(3*b+8)
        stretches = 2*(b+1)*(2*b+1)
        assert b*(stretches+4) < b**64 and 2*b*b**8 < b**64
    shapes = 0
    for arrows in range(9):
        for a, order, text in types(arrows):
            assert parse(text) == a
            if order <= 5:
                assert bounds(a)[4] == 65+2*arrows
                shapes += 1
    print(counts, "prices,", shapes, "type sizes,", sum(LEVELS), "levels used")


def shuffle(xs, rng):
    xs = list(xs)
    rng.shuffle(xs)
    return xs


def later_copies(seq, rng):
    """Any of two new copies can supply a first on any participating word.

    Retain the original order of those firsts. A late reading may be
    omitted or inserted at any subsequent position.
    """
    out = []
    for old in seq:
        i = rng.randrange(2)
        out.append((*old, i))
        if rng.randrange(3):
            out.append((*old, 1-i))
    # Shuffle late occurrences freely within the permitted suffix.
    first = {}
    for a in out:
        first.setdefault(a[:-1], a)
    for a in out[:]:
        if first[a[:-1]] != a:
            out.remove(a)
            p = out.index(first[a[:-1]])
            out.insert(rng.randrange(p+1, len(out)+1), a)
    assert list(dict.fromkeys(x[:-1] for x in out)) == seq
    return out


def trial(rng, k, r, n, totals):
    # Ordered disjoint blocks, with permutations of the same names.
    names, regions = range(n), range(r)
    streams, expanded = [], []
    for i in range(k):
        blocks = [[] for _ in regions]
        for x in shuffle(names, rng):
            blocks[rng.randrange(r)].append(x)
        pieces = shuffle(regions, rng)
        streams.append([(b, x) for b in pieces for x in blocks[b]])
        result = []
        for b in pieces:
            # One priority calculation for each region. Last region may
            # have lost late copies. Each leading copy has all its firsts.
            for j in [b] + shuffle(set(regions)-{b}, rng):
                if b == pieces[-1] and j != b and rng.randrange(2):
                    continue
                result.extend((x, j) for x in blocks[b])
        assert list(dict.fromkeys(x for x, _ in result)) == [x for _, x in streams[-1]]
        expanded.append(later_copies(result, rng))

    original = [{x: j for j, (_, x) in enumerate(line)} for line in streams]
    layout = [tuple(dict((x, b) for b, x in line)[x] for line in streams)
              for x in names]
    minimal = {x for x in names if not any(
        all(line[y] < line[x] for line in original) for y in names)}
    firsts = []
    order = []
    for line in expanded:
        first = {}
        for j, a in enumerate(line):
            first.setdefault(a[0], j)
        firsts.append(first)
        order.append({a: j for j, a in enumerate(line)})
    all_rows = list(product(names, regions, range(2)))

    for a in all_rows:
        x, copy, _ = a
        vis = {i for i in range(k) if a in order[i]}
        if len(vis) < k:
            totals["partial"] += 1
        if not vis:
            totals["invisible"] += 1
        pattern = layout[x]
        same = [y for y in names if layout[y] == pattern]
        if len(set(pattern)) > 1:
            totals["mixed"] += 1
            proj = {i for i in vis if pattern[i] == copy}
            # Try every admissible local witness from this calculation.
            reps = {y for y in same for j in range(2) if all(
                (y, copy, j) in order[i] and order[i][y, copy, j] <= order[i][a]
                for i in proj)}
        elif not set(same) & minimal:
            totals["omitted"] += 1
            def before(y):
                u = min(z for z in minimal if all(line[z] < line[y] for line in original))
                return u, {i for i in range(k) if layout[u][i] != pattern[i]}
            _, left = before(x)
            assert left
            proj = vis - left
            reps = {before(y)[0] for y in same if before(y)[1] == left
                    for j, z in product(regions, range(2)) if all(
                        (y, j, z) in order[i] and order[i][y, j, z] <= order[i][a]
                        for i in proj)}
        else:
            if copy == pattern[0]:
                totals["central"] += 1  # central lemma is a separate obligation
                continue
            totals["late"] += 1
            reps = set(same)
        assert reps
        for y in reps:
            assert all(firsts[i][y] <= order[i][a] for i in vis)
            totals["compared"] += 1


def run():
    accounting()
    rng = Random(970)
    totals = Counter()
    for n in range(480):
        trial(rng, 2+n % 4, 2+n % 3, rng.randrange(4, 12), totals)
    assert all(totals[s] for s in ["mixed", "omitted", "late", "partial", "invisible"])
    print("480 displays,", dict(sorted(totals.items())))
    show("(("+"(o -> o -> o) -> "*4+"o) -> o) -> o")


if __name__ == "__main__":
    if len(argv) > 1:
        show(" ".join(argv[1:]))
    else:
        run()
