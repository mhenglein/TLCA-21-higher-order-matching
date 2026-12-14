"""Small exact checks of the edge-product argument in Sections 208–211.

Use paths on 3, 2, 2 vertices. Enumerate every Boolean table. In
particular a coordinate bound for edge products need not hold unchanged
on a whole connected product.
"""
from collections import Counter
from itertools import product


def support(table, box):
    """Vary one coordinate at a time, fixing every other entry."""
    points = list(product(*box))
    return {i for i, axis in enumerate(box)
            if any(table[p] != table[p[:i] + (x,) + p[i+1:]]
                   for p in points for x in axis)}


def mixed(table, lo, hi):
    """Difference along the ternary path, then both binary axes."""
    return sum((1 if y == z else -1) * (table[hi, y, z] - table[lo, y, z])
               for y, z in product(range(2), repeat=2))


def check():
    box = (range(3), range(2), range(2))
    points = list(product(*box))
    edges = [(range(i, i + 2), *box[1:]) for i in range(2)]
    counts = Counter()
    for bits in product(range(2), repeat=len(points)):
        table = dict(zip(points, bits))
        full = len(support(table, box))
        local = max(len(support(table, e)) for e in edges)
        counts[local, full] += 1
        assert mixed(table, 0, 2) == mixed(table, 0, 1) + mixed(table, 1, 2)
        if local <= 2:
            assert all(mixed(table, i, j) == 0 for i, j in [(0, 1), (1, 2), (0, 2)])
        if local <= 1:
            assert full == local

    witness = {(x, y, z): (y, 0, z)[x] for x, y, z in points}
    assert [support(witness, e) for e in edges] == [{0, 1}, {0, 2}]
    assert support(witness, box) == {0, 1, 2}
    assert sum(counts.values()) == 4096
    print("Boolean tables by (maximum edge support, full support)", dict(sorted(counts.items())))


if __name__ == "__main__":
    check()
