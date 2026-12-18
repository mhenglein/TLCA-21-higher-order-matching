"""Finite checks for the multi-word splits in many_readings.md.

A word keeps *all* occurrences tagged with their original identities.
The artificially generated lifts need only preserve first orders. They
test the comparison argument, not the existence proof for the lifts.
"""
from collections import Counter, defaultdict
from random import Random


class Display:
    def __init__(self, words):
        self.words = words
        self.k = len(words)
        self.locus = [{x: j for j, x in enumerate(row)} for row in words]
        self.first = [{x: i for i, (x, c) in reversed(list(enumerate(row)))}
                      for row in words]
        self.items = set(words[0])
        assert all(len(w) == len(self.items) and set(w) == self.items for w in words)

    def prior(self, x, y, group):
        return all(self.first[t][x] <= self.locus[t][y] for t in group)

    def cover(self, ids, fields):
        """Greedy representatives for a projection, from these identities."""
        pay = set()
        for y in sorted(self.items):
            if y[0] in ids and not any(self.prior(x, y, fields) for x in pay):
                pay.add(y[0])
        self.check(ids, pay, fields)
        return pay

    def check(self, ids, pay, fields=None):
        if fields is None:
            fields = range(self.k)
        for y in self.items:
            if y[0] in ids:
                assert any(self.prior(x, y, fields) for x in pay)
                stats["occurrences checked"] += 1

    def projects(self, orig):
        for t, w in enumerate(self.words):
            assert list(dict.fromkeys(x for x, _ in w)) == orig[t]

    def cut(self, x, t):
        return self.first[t][x]


def fresh(order, rand, mode):
    # In the first mode one different copy wins per word. The other
    # mode allows late readings even before the next first occurrence.
    k = len(order)
    words = []
    for t, seq in enumerate(order):
        w = []
        if mode:
            lead = [(x, t) for x in seq]
            tail = [(x, c) for x in seq for c in range(k) if t != c]
            rand.shuffle(tail)
            w = lead + tail
        else:
            for x in reversed(seq):
                slots = rand.sample(range(3), 3)
                for c in slots[1:]:
                    w.insert(rand.randint(0, len(w)), (x, c))
                w.insert(0, (x, slots[0]))
        words.append(w)
    a = Display(words)
    a.projects(order)
    return a


def insert(a, d, anchor):
    words = []
    offset = 1 + max(i for _, i in a.items)
    for t, w in enumerate(a.words):
        j = a.cut(anchor, t)
        words.append(w[:j] + [(x, offset+c) for x, c in d.words[t]] + w[j:])
    return Display(words)


def split(order, ids, cut, a, d, earlier=None, later=None):
    a.projects(order)
    d.projects(order)
    k = len(order)
    fields = set(range(k))
    groups = defaultdict(set)
    for x in sorted(ids):
        low = tuple(t for t in fields if order[t].index(x) < order[t].index(cut))
        groups[low].add(x)
    reps = set()
    for low, group in groups.items():
        high = fields-set(low)
        if not high or not low:
            if low:
                head = a.cover(group, fields) if earlier is None else earlier
                a.check(group, head)
            else:
                head = d.cover(group, fields) if later is None else later
                d.check(group, head)
            reps.update(head)
            reps.add(min(group))
        else:
            left = a.cover(group, low)
            right = d.cover(group, high)
            reps.update(left | right)
            stats["mixed groups"] += 1
            stats["nonidentity choices"] += 2*len(group) - len(left) - len(right)
            stats["crossed old cut"] += sum(
                a.locus[t][y] >= a.first[t][cut]
                for t in low for y in a.items if y[0] in group)
    joined = insert(a, d, cut)
    joined.projects(order)
    joined.check(ids, reps)
    stats["different first copies"] += int(len({
        w[a.first[t][cut]][1] for t, w in enumerate(a.words)
    }) > 1)
    stats["splits"] += 1
    return joined, reps


def two_cuts(seq, rng):
    k = len(seq)
    n = len(seq[0])
    # A minimal row inside the middle interval on every word.
    pick = seq[0][0]
    order = []
    for line in seq:
        row = list(line)
        i = row.index(pick)
        row.insert(rng.randint(i+1, n), -1)
        row.insert(rng.randint(0, i), -2)
        order.append(row)
    start = set(range(n))
    after = {x for x in start if all(w.index(x) > w.index(-2) for w in order)}
    assert not any(all(w.index(x) < w.index(-2) for w in order) for x in start)
    middle = {x for x in after if all(w.index(x) < w.index(-1) for w in order)}
    assert pick in middle
    a = fresh(order, rng, rng.randrange(2))
    d = fresh(order, rng, rng.randrange(2))
    right, pay = split(order, after, -1, a, d, a.cover(middle, range(k)), {pick})
    left = fresh(order, rng, rng.randrange(2))
    split(order, start, -2, left, right, set(), pay)
    stats['two cuts'] += 1


def outside_intervals(seq, rng):
    k = len(seq)
    n = len(seq[0])
    at = [[w.index(x) for w in seq] for x in range(n)]
    lo = [rng.randrange(1+n//3) for _ in seq]
    hi = [rng.randrange(n-n//3, n+1) for _ in seq]

    def le(x, y):
        return all(i <= j for i, j in zip(at[x], at[y]))

    minimal = {i for i in range(n) if not any(
        j != i and le(j, i) for j in range(n))}
    inner = {i for i in range(n) if all(
        lo[t] <= at[i][t] < hi[t] for t in range(k))}
    good = {i for i in inner if any(le(q, i) for q in minimal & inner)}
    assert minimal & inner == {i for i in good if not any(
        j != i and le(j, i) for j in good)}
    display = fresh(seq, rng, rng.randrange(2))
    earlier = {}
    groups = defaultdict(set)
    for i in sorted(inner-good):
        x = next(q for q in sorted(minimal) if le(q, i))
        early = tuple(t for t in range(k) if at[x][t] < lo[t])
        assert early
        earlier[i] = x
        groups[early].add(i)
    for early, group in groups.items():
        late = set(range(k))-set(early)
        picked = display.cover(group, late)
        reps = {earlier[x] for x in picked}
        assert len(reps) <= len(picked)
        display.check(group, reps)
        stats['omitted rows'] += len(group)
        stats['predecessor swaps'] += len(picked)
    stats['intervals'] += 1

def worked():
    # First two words reverse the positions. Last word has y first.
    original = [[0, 1, 2, -1], [2, 1, 0, -1], [-1, 1, 0, 2]]
    a = Display([[(x, c) for c in ([1, 0] if t == 1 else [0, 1])
                  for x in seq] for t, seq in enumerate(original)])
    d = Display([[(x, 0) for x in seq] for seq in original])
    a.projects(original)
    d.projects(original)
    both = insert(a, d, -1)
    both.projects(original)
    for c, x in [(0, 0), (1, 2), (2, 1)]:
        for y in range(3):
            assert both.prior(x, (y, c), range(3))
    assert all(not a.prior(x, (1, 0), range(3)) for x in [0, 2])
    print("worked example, nine full comparisons")


def controls():
    worked()
    rng = Random(210063)
    for k in range(2, 8):
        for _ in range(80):
            n = rng.randint(6, 18)
            seq = [rng.sample(range(n), n) for _ in range(k)]
            two_cuts(seq, rng)
            outside_intervals(seq, rng)
    # Encourage groups of omitted rows in high dimensions.
    for k in range(3, 8):
        for _ in range(100):
            n = 12
            seq = [[0] + rng.sample(range(1, n), n-1) for _ in range(k)]
            outside_intervals(seq, rng)
    print(dict(stats))


if __name__ == "__main__":
    stats = Counter()
    controls()
