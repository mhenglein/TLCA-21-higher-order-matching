"""Tests of the graph construction in audit §16. Python 3, no packages.

Two abstract records share one slot per stage. Each stage after
the first has one incoming edge from an earlier stage on that record.
The labels are uniform so every forced identification is compatible.
These are graph tests only. They do not generate game plays.
"""
from itertools import product


def classes(nodes, edges):
    """Least identification of same-leaf children of equivalent parents."""
    root = {v: v for v in nodes}
    while True:
        seen = {}
        for parent, leaf, child in edges:
            x = root[child]
            y = seen.setdefault((root[parent], leaf), x)
            if x != y:
                root = {v: y if z == x else z for v, z in root.items()}
                break
        else:
            return root


def check(pair):
    original, split = [], []
    copies = set()
    for record in pair:
        depth = [0]
        copies.add((0, 0))
        for j, (parent, leaf) in enumerate(record, start=1):
            depth.append(1 + depth[parent])
            copies.add((j, depth[j]))
            original.append((parent, leaf, j))
            split.append(((parent, depth[parent]), leaf, (j, depth[j])))
    n = len(pair[0]) + 1
    assert len(copies) <= len(pair) * n
    old, new = classes(range(n), original), classes(copies, split)
    for (v, d), (w, e) in new.items():
        assert old[v] == old[w] and d == e
    for p, _, c in split:
        assert new[p][1] + 1 == new[c][1]
    return any(old[p] == old[c] for p, _, c in original)


if __name__ == "__main__":
    # r → p in both records. The second parent of q is p.
    assert check((((0, 0), (0, 0)), ((0, 0), (1, 0))))
    for size in (3, 4, 5):
        choices = [list(product(range(j), range(2))) for j in range(1, size)]
        records = list(product(*choices))
        loops = sum(check(pair) for pair in product(records, repeat=2))
        print(size, "slots,", len(records)**2, "pairs,", loops,
              "with an original self-loop after identification")
