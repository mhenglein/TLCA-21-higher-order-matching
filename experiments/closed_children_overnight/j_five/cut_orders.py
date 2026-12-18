"""Checks of the comparison rules in cut_orders.md, Python 3.9+."""
from collections import Counter, defaultdict
from random import Random


def pointwise(xs, ys):
    return all(x <= y for x, y in zip(xs, ys))


class Partial:
    def __init__(self, rows, items):
        # Include occurrences invisible on every track.
        self.rows, self.items = rows, items
        self.first = []
        self.pos = []
        self.words = range(len(rows))
        for row in rows:
            index = {x: i for i, x in enumerate(row)}
            assert len(index) == len(row) and set(index) <= items
            self.pos.append(index)
            self.first.append({x: i for (x, _), i in reversed(list(index.items()))})

    def project(self, expected):
        for row, old in zip(self.rows, expected):
            assert list(dict.fromkeys(x for x, _ in row)) == list(old)

    def earlier(self, x, item, fields):
        return all(item not in self.pos[t] or
                   (x in self.first[t] and self.first[t][x] <= self.pos[t][item])
                   for t in fields)

    def check(self, ids, answer, stats):
        for y in self.items:
            if y[0] in ids:
                assert any(self.earlier(x, y, self.words) for x in answer)
                count = sum(y in p for p in self.pos)
                stats["erased"] += int(count == 0)
                stats["partial"] += int(0 < count < len(self.rows))
                stats["checked"] += 1

    def choose(self, ids, fields):
        result = set()
        for y in sorted(self.items):
            if y[0] in ids and not any(self.earlier(x, y, fields) for x in result):
                result.add(y[0])
        return result


def lift(orders, rng):
    copies = rng.randint(2, 5)
    items = {(x, i) for row in orders for x in row for i in range(copies)}
    rows = []
    for seq in orders:
        w = []
        for x in reversed(seq):
            some = rng.sample(range(copies), rng.randint(1, copies))
            for i in some[1:]:
                w.insert(rng.randint(0, len(w)), (x, i))
            w.insert(0, (x, some[0]))
        rows.append(w)
    out = Partial(rows, items)
    out.project(orders)
    return out


def test_split(rng, k, stats):
    n = rng.randint(4, 15)
    ids = set(range(n))
    orders = [rng.sample(range(n), n) for _ in range(k)]
    clip = set(rng.sample(range(k), rng.randint(1, k)))
    for t, row in enumerate(orders):
        if t not in clip or rng.randrange(3):
            row.insert(rng.randint(0, n), -1)
    a, d = lift(orders, rng), lift(orders, rng)
    groups = defaultdict(set)
    for x in sorted(ids):
        before = tuple(t for t, w in enumerate(orders)
                       if -1 not in w or w.index(x) < w.index(-1))
        groups[before].add(x)
    chosen = set()
    for before, group in groups.items():
        after = set(range(k)) - set(before)
        if before:
            chosen.update(a.choose(group, before))
        if after:
            chosen.update(d.choose(group, after))
        if not before or not after:
            chosen.add(min(group))
        else:
            stats["mixed"] += 1

    def tag(z):
        x, i = z
        return (x, -1-i)

    all_items = a.items | {tag(z) for z in d.items}
    joined = []
    for t in range(k):
        left, right = a.rows[t], [tag(z) for z in d.rows[t]]
        c = a.first[t].get(-1)
        if c is None:
            joined.append(left)
            stats["omit whole"] += 1
        elif t in clip:
            joined.append(left[:c] + right)
            stats["replace ending"] += 1
        else:
            joined.append(left[:c] + right + left[c:])
    result = Partial(joined, all_items)
    result.project(orders)
    result.check(ids, chosen, stats)
    stats["splits"] += 1


def test_replace(rng, k, stats):
    n = 12
    orders = [rng.sample(range(n), n) for _ in range(k)]
    if rng.randrange(2):
        for row in orders:
            row.insert(0, row.pop(row.index(0)))
    ids = set(range(n))
    coord = {x: [row.index(x) for row in orders] for x in ids}
    mins = {x for x in ids if all(x == y or not pointwise(coord[y], coord[x])
                                for y in ids)}
    lo = [rng.randrange(4) for _ in range(k)]
    hi = [rng.randrange(9, n) for _ in range(k)]
    part = {x for x in ids if pointwise(lo, coord[x]) and pointwise(coord[x], hi)}
    a = lift(orders, rng)
    replace = {}
    missing = defaultdict(set)
    for x in sorted(part):
        possible = {y for y in mins if pointwise(coord[y], coord[x])}
        if possible & part:
            continue
        y = min(possible)
        fields = tuple(t for t in range(k) if coord[y][t] < lo[t])
        assert fields
        missing[fields].add(x)
        replace[x] = y
    for early, group in missing.items():
        choices = a.choose(group, set(range(k))-set(early))
        a.check(group, {replace[x] for x in choices}, stats)
        stats["replacements"] += len(choices)
    stats["parts"] += 1


def test_regions(rng, k, stats):
    # Within one assignment of coordinates to regions. On a track
    # ending here only the leader in this region keeps this part.
    n = rng.randint(3, 14)
    ids = set(range(n))
    owners = list(range(rng.randint(2, k)))
    route = owners + rng.choices(owners, k=k-len(owners))
    rng.shuffle(route)
    clipped = set(rng.sample(range(k), rng.randint(1, k)))
    orders = [rng.sample(range(n), n) for _ in range(k)]
    leads = {i: lift(orders, rng) for i in owners}
    chosen = {x for i, a in leads.items()
              for x in a.choose(ids, {t for t in range(k) if route[t] == i})}
    start = {}
    for i in owners:
        others = [j for j in owners if j != i]
        rng.shuffle(others)
        start[i] = [i] + others
    items = {(x, (i, c)) for i, a in leads.items() for x, c in a.items}
    seq = []
    for t, i in enumerate(route):
        copies = [i] if t in clipped else start[i]
        seq.append([(x, (j, c)) for j in copies for x, c in leads[j].rows[t]])
    joint = Partial(seq, items)
    joint.project(orders)
    joint.check(ids, chosen, stats)
    stats["regions"] += 1


def test_prefix(rng, stats):
    # End selections of different lengths are interleaved in order.
    for _ in range(5000):
        n = rng.randint(1, 12)
        indices = rng.sample(range(20), n)
        seqs = []
        for _ in range(rng.randint(2, 6)):
            prefix = indices[:rng.randint(0, n)]
            full = []
            for i in prefix:
                full.append(i)
                full.extend(rng.choices(full, k=rng.randint(0, 2)))
            seqs.append(full)
        length = max(len(set(a)) for a in seqs)
        stats["unequal"] += int(len({len(set(a)) for a in seqs}) > 1)
        out = []
        while any(seqs):
            use = rng.choice([x for x in seqs if x])
            out.append(use.pop(0))
        assert list(dict.fromkeys(out)) == indices[:length]
        stats["unions"] += 1


if __name__ == "__main__":
    counts = Counter()
    random = Random(210068)
    for num in range(2, 8):
        for _ in range(125):
            test_split(random, num, counts)
            test_replace(random, num, counts)
            test_regions(random, num, counts)
    test_prefix(random, counts)
    print(dict(sorted(counts.items())))
