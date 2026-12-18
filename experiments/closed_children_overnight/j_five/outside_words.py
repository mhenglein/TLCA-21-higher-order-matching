"""Order checks for outside_words.md. Python 3.9+."""
from collections import Counter
from itertools import permutations, product
from random import Random

from copy_regions import nested


def minima(orders):
    low = {}
    for t, seq in enumerate(orders):
        for i, y in enumerate(seq):
            low.setdefault(y[1], [None, None])
            if low[y[1]][t] is None:
                low[y[1]][t] = i
    return low


def check(orders, actual, reps, cnt):
    low = minima(orders)
    first = {x: i for i, x in enumerate(orders[0])}
    assert set(first) == set(orders[1]) and len(first) == len(orders[1])
    for j, y in enumerate(orders[1]):
        if y in actual:
            assert any(low[x][0] <= first[y] and low[x][1] <= j for x in reps)
            cnt['checks'] += 1


def below(a, x):
    return all(i <= j for i, j in zip(a, x))


def debt_pairs(rng, perm, cnt):
    rows = list(enumerate(perm))
    small = [i for i, x in rows
             if not any(other != rows[i] and below(other, rows[i]) for other in rows)]
    # Choose the middle interval on each word so that it contains p.
    p = rng.choice(small)
    low = [rng.randint(0, a) for a in rows[p]]
    high = [rng.randint(a, len(rows)-1) for a in rows[p]]

    def region(t, x):
        v = rows[x][t]
        return 'L' if v < low[t] else 'R' if v > high[t] else 'M'

    inside = {i for i, _ in rows if all(region(t, i) == 'M' for t in range(2))}
    direct = {i for i in inside if any(below(rows[a], rows[i])
                                       for a in inside.intersection(small))}
    other = inside - direct
    assert p in direct
    assert {i for i in direct if not any(j != i and below(rows[j], rows[i])
                                         for j in direct)} == inside.intersection(small)
    cnt['inner without inner minimum'] += len(other)
    supply = nested(3, 6)
    # Two extra middle copies with independent orders in the three
    # regions, and the original supplies. Reserve empty edges at M_3.
    extra = {'L': {1: 7, 2: 8}, 'M': {3: 7}, 'R': {4: 8, 5: 7}}
    if rng.randrange(2):
        extra['L'] = {1: 8, 2: 7}
    orders = []
    cut = [[], []]
    for t in range(2):
        parts = {z: [i for i in sorted(range(len(rows)), key=lambda v: rows[v][t])
                     if region(t, i) == z] for z in 'LMR'}
        word = []
        for j, z in supply:
            if z == 'M' and j == 3:
                cut[t].append(len(word))
                for h in [7, 8, j]:
                    word.extend((h, v) for v in parts[z])
                cut[t].append(len(word))
            else:
                for v in parts[z]:
                    if j in extra[z]:
                        word.append((extra[z][j], v))
                    word.append((j, v))
        orders.append(word)
    lowpos = minima(orders)
    for t in range(2):
        assert sorted(lowpos, key=lambda i: lowpos[i][t]) == sorted(
            lowpos, key=lambda i: rows[i][t])

    # For the recursive group this test uses every identity in it.
    # The part under test is what to do about the omitted pairs.
    pay = set(direct)
    for t in range(2):
        pool = [x for x in small if region(t, x) == 'L'
                and region(1-t, x) == 'M']
        if pool:
            pay.add(min(pool, key=lambda i: lowpos[i][1-t]))
    assert len(pay) <= len(direct)+2
    check(orders, {y for y in orders[0] if y[1] in inside}, pay, cnt)
    pay.add(p)

    # Two actual order embeddings at the common edges, right then left.
    # An occurrence includes its copy number, independently of origin.
    num = 9
    for edge in (1, 0):
        at = [cut[t][edge] for t in range(2)]
        earlier = [set(orders[t][:at[t]]) for t in range(2)]
        if edge == 0:
            assert not earlier[0].intersection(earlier[1])
        for t in range(2):
            mixed = earlier[t] - earlier[1-t]
            if mixed:
                for other_t in range(2):
                    pay.add(next(y[1] for y in orders[other_t] if y in mixed))
                cnt['mixed classes'] += 1
        for t in range(2):
            orders[t][at[t]:at[t]] = [(r+num, x) for r, x in orders[t]]
        num *= 2

    assert len(pay) <= len(direct)+11
    check(orders, set(orders[0]), pay, cnt)
    cnt['tests'] += 1

def key_pairs(perm, nkeys, cnt):
    # Test the split before recursion. When the first tied key is
    # nonminimal, at most two original crossing witnesses are needed.
    n = len(perm)
    for xkeys in permutations_as_blocks(n, nkeys):
        for ykeys in permutations_as_blocks(n, nkeys):
            slots = [(xkeys[i], ykeys[v]) for i, v in enumerate(perm)]
            tied = {i for i, (a, b) in enumerate(slots) if a == b}
            if not tied:
                continue
            c = min(slots[i][0] for i in tied)
            group = {i for i in tied if slots[i][0] == c}
            rows = list(enumerate(perm))
            minimal = {i for i, v in rows if not any(below(q, rows[i]) and q != rows[i]
                                                     for q in rows)}
            if group & minimal:
                assert not any(max(a, b) < c for a, b in slots)
                cnt['minimal key'] += 1
                continue
            both = [i for i, p in enumerate(slots) if max(p) < c]
            if both:
                controls = set(both[:1])
            else:
                controls = set()
                for t in range(2):
                    earlier = [i for i in minimal if slots[i][t] < c
                               and slots[i][1-t] == c]
                    if earlier:
                        controls.add(min(earlier, key=lambda i: rows[i][1-t]))
            assert len(controls) <= 2
            assert all(any(below(rows[h], rows[i]) for h in controls) for i in group)
            cnt['nonminimal key'] += 1


def permutations_as_blocks(n, width):
    return [a for a in product(range(width), repeat=n) if list(a) == sorted(a)]


def controls():
    rng = Random(210062)
    cnt = Counter()
    for n in range(1, 7):
        for perm in permutations(range(n)):
            debt_pairs(rng, perm, cnt)
            if n <= 4:
                key_pairs(perm, 3, cnt)
    for _ in range(1000):
        perm = list(range(rng.randint(7, 25)))
        rng.shuffle(perm)
        debt_pairs(rng, perm, cnt)
    print(dict(cnt))


if __name__ == '__main__':
    controls()
