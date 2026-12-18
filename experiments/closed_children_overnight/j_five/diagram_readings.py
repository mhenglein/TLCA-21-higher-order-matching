"""Order and disjointness checks for diagram_readings.md, Python 3.9+."""
from collections import Counter
from itertools import combinations
from random import Random


def profile(a, b):
    # A pair of paths of one point. Record common slot names and
    # comparisons in every shared slot, including ties at a bare key.
    result = []
    for (i, x), (j, y) in zip(a, b):
        if i != j:
            break
        result.append((i, (x > y)-(x < y)))
        if x != y:
            break
    return result


def order_key(position, t):
    # The order of sibling slots can reverse on different readers.
    return tuple((i if (d+t) % 2 else -i, x)
                 for d, (i, x) in enumerate(position))


def trial(rng, stats):
    n, height, blocks = rng.randint(4, 9), rng.randint(1, 4), rng.randint(2, 6)
    names = list(range(rng.randint(8, 24)))
    taken = set()

    def fresh():
        for _ in range(120):
            path = tuple((rng.randrange(3), rng.randrange(96 if height == 1 else 8)) for _ in range(height))
            if path not in taken:
                taken.add(path)
                return path
        raise AssertionError('no new path in 120 draws')

    data = {}
    for p in names:
        row = {}
        for t in rng.sample(range(n), rng.randint(1, n)):
            row[t] = rng.choice(list(row.values())) if row and rng.randrange(2) else fresh()
        data[p] = row
    anchor = rng.choice(sorted(taken))
    # Follow the path through the held keys. On first departure, use
    # a separate copy order for the sibling slot or the side interval.
    rank = {}

    def refine(path, c):
        out = []
        changed = False
        for d, (i, x) in enumerate(path):
            child, k = anchor[d]
            if changed:
                y = (0, 0, x)
            elif i == child and x == k and d+1 != height:
                y = (0, 0, x)
            else:
                side = (x > k) - (x < k) if i == child else 0
                region = (d, i, side)
                if region not in rank:
                    rank[region] = rng.sample(range(blocks), blocks)
                y = (side, rank[region][c], x)
                changed = True
                if side == 0 and child == i:
                    assert d == height-1 and path == anchor
            out.append((i, y))
        assert changed
        return tuple(out)

    new = {}
    owner = {}
    for p, row in data.items():
        for c in range(blocks):
            new[p, c] = {t: refine(path, c) for t, path in row.items()}
            for t, path in new[p, c].items():
                assert owner.setdefault(path, (p, c)) == (p, c)
                assert tuple((i, y[-1]) for i, y in path) == row[t]
                stats["readings"] += 1
            for t, u in combinations(row, 2):
                before = profile(row[t], row[u])
                assert before == profile(new[p, c][t], new[p, c][u])
                stats["comparisons"] += 1
                stats["bare ties"] += int(row[t] == row[u])
                stats["below nonbare tie"] += int(len(before) > 1)
    for t in range(n):
        old_order = sorted((p for p in names if t in data[p]),
                           key=lambda p: order_key(data[p][t], t))
        full = sorted((q for q in new if t in new[q]),
                      key=lambda q: order_key(new[q][t], t))
        assert list(dict.fromkeys(p for p, c in full)) == old_order
        for c in range(blocks):
            assert [p for p, j in full if c == j] == old_order
    stats["regions"] += len(rank)
    stats["diagrams"] += 1


def controls():
    rng, stats = Random(210064), Counter()
    for _ in range(750):
        trial(rng, stats)
    print(dict(stats))


if __name__ == "__main__":
    controls()
