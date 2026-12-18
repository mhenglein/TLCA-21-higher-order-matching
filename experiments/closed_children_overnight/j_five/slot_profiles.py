"""Small comparisons for the last payment test at J. Python 3.9+, -B.

This uses abstract candidates with their own local tests already checked.
It does not construct the base diagrams or check correspondence to terms.
"""
from collections import Counter
from itertools import product
from random import Random

from return_bound import HIGH, LOW, PTS, TRACKS, can_precede, exact, place, route


def masks():
    # Four point types on a track of one to four entries. Each can occur many times,
    # with independent top keys, including when its inner order is reversed.
    # A pair witnesses any violation of the initial segment condition.
    stats = Counter()
    for size in range(1, 5):
        for entries in product(range(size), repeat=4):
            for selected in product((False, True), repeat=4):
                # Place two copies by both orders of disjoint key bands.
                ok = True
                for i, j in product(range(4), repeat=2):
                    if selected[i] or not selected[j]:
                        continue
                    for left, right in ((0, 1), (1, 0)):
                        if (entries[i], left) < (entries[j], right):
                            ok = False
                last = max((e for e, yn in zip(entries, selected) if yn), default=-1)
                one_cut = all((e <= last) == yn for e, yn in zip(entries, selected))
                assert one_cut == ok
                stats['masks'] += 1
                stats['valid'] += ok
                stats['split tie'] += any(selected[i] != selected[j] and e == f
                                         for i, e in enumerate(entries)
                                         for j, f in enumerate(entries))
    return dict(stats)


def limits():
    # For each track give the first disallowed pair. -1 means no obligation.
    return [[-1] + list(range(1 + sum(map(len, track)))) for track in TRACKS]


def root_test(positions, cuts):
    # Inspect every incidence in the chosen prefix, including repeated
    # readings in separate pieces of the same word.
    for track, c, row in zip(TRACKS, cuts, positions):
        if c < 0:
            continue
        allowed = [(i, e) for i, part in enumerate(track) for e in part][:c]
        if not any((piece, entry) in allowed for piece, entry, _, _ in row):
            return False
    return True


def root_offer(offer, cuts):
    for track, c, at in zip(TRACKS, cuts, offer):
        if c < 0:
            continue
        if not at or sum(map(len, track[:at[0]])) + at[1] >= c:
            return False
    return True


def bit_ok(bits):  # one membership and one directed inclusion, low bit on left
    return bits & 3 != 1


def covers(slot, bits, need):
    return bool((1 << slot) & need[1]) and bits & need[2] == need[2]


# Candidate = (exit, offered index signature, actual union, positions, next debts).
# May repeat an offered index in unrelated candidates. A debt is
# (exit, eligible signatures, required union, retained references).
def directly(rows):
    done = set()
    while True:
        eligible = [rows[j] for j in sorted(done)]
        new = {i for i, (t, _, _, _, debts) in enumerate(rows) if all(
            d[0] >= t and any(d[0] == child[0] and covers(child[1], child[2], d)
                              and can_precede(child[3], d[3]) for child in eligible)
            for d in debts)}
        if new == done:
            return done
        assert done <= new
        done = new


def key(r):
    return r[:3]+(route(r[3]),)


def usable(offer, d):
    return offer[0] == d[0] and covers(offer[1], offer[2], d)


def relative(row, d):
    return usable(row, d) and all(not y or x and x <= y
                                  for x, y in zip(row[3], route(d[3])))


def profiles(rows):
    done = {}
    for rank in range(1+len(rows)):
        new = {}
        for i, r in enumerate(rows):
            out = key(r)
            if out in done or out in new:
                continue
            sons = []
            for d in r[4]:
                choice = next((a for a in done if a[0] >= r[0] and relative(a, d)), None)
                if choice is None:
                    break
                sons.append(choice)
            else:
                new[out] = (rank, i, tuple(sons))
        if not new:
            return done
        done.update(new)
    raise AssertionError('stage bound')


def realize(rows, done, labels):
    # Resolve all roots and then check the strict comparisons of actual
    # positions. Place the calls in stage order on every top entry.
    accepted, use = set(), set()
    for i, label in enumerate(labels):
        witness = next((a for a in done if usable(a, label) and root_offer(a[3], label[3])), None)
        if witness is not None:
            row = rows[done[witness][1]]
            assert usable(row, label) and root_test(row[3], label[3])
            use.add(witness)
            accepted.add(i)
    needed = set(use)
    for out in reversed(done):
        if out in needed:
            needed.update(done[out][2])
    by_stage = [a for a in done if a in needed]
    bands = {a: {e: (2*i, 2*i+1) for e in LOW} for i, a in enumerate(by_stage)}
    calls = sorted(needed, key=lambda a: (a[0], -done[a][0]))
    also_child = set()
    for j, out in enumerate(calls):
        rank, i, sons = done[out]
        row = rows[i]
        assert len(sons) == len(row[4])
        for a, d in zip(sons, row[4]):
            child = rows[done[a][1]]
            assert done[a][0] < rank and a in calls[j+1:]
            assert usable(child, d)
            assert exact(child[3], d[3], bands[a], bands[out])
            also_child.add(a)
    return accepted, len(calls), len(use & also_child)


def systems():
    rng = Random(210523)
    stats = Counter()
    for _ in range(1000):
        def debt(t):
            return rng.randrange(t, 3), rng.randrange(1, 4), rng.randrange(8), rng.choice(PTS)

        rows = []
        for _ in range(12):
            t = rng.randrange(3)
            bits = rng.choice([i for i in range(8) if bit_ok(i)])
            rows.append((t, rng.randrange(2), bits, rng.choice(PTS),
                         tuple(debt(t) for _ in range(rng.randrange(3)))))
        labels = [(rng.randrange(3), rng.randrange(1, 4), rng.randrange(8),
                   tuple(rng.choice(x) for x in limits())) for _ in range(24)]
        labels.extend((t, 1 << slot, bits, (-1, -1)) for t, slot, bits, _, _ in rows)
        direct = directly(rows)
        done = profiles(rows)
        assert {key(rows[i]) for i in direct} == set(done)
        # Two signatures, two states for the membership, three for
        # the ordered bit pair, three visible pairs or absence per word.
        assert len(done) <= 3*2*2*3*4**2
        actual, ncalls, common = realize(rows, done, labels)
        expected = {i for i, lab in enumerate(labels) if any(
            usable(rows[j], lab) and root_test(rows[j][3], lab[3]) for j in direct)}
        assert expected == actual
        stats['systems'] += 1
        stats['checks'] += len(labels)
        stats['successes'] += len(actual)
        stats['used in both roles'] += common
        stats['calls'] += ncalls
        stats['duplicates'] += len(direct)-len(done)
    assert stats['used in both roles'] and stats['duplicates']
    return dict(stats)


def thinning():
    rng = Random(210524)
    stats = Counter()
    for _ in range(1000):
        # Same index can be first in a different piece on each word.
        # Bare serial breaks ties. No equality of bare keys is required.
        positions = [(rng.randrange(3), rng.randrange(8), rng.choice(PTS)) for _ in range(25)]
        def trace(ids):
            support = {}
            readings = []
            for i in ids:
                slot, bits, _ = positions[i]
                support[slot] = bits | support.get(slot, 0)
            for j in range(2):
                events = sorted((place(j, x, LOW, i), s, i)
                                for i in ids for s, _, p in [positions[i]] for x in p[j])
                head = {}
                for _, slot, i in events:
                    head.setdefault(slot, i)
                readings.append(tuple(head.items()))
            return support, readings

        all_ids = range(len(positions))
        old = trace(all_ids)
        selected = {i for w in old[1] for _, i in w}
        for s in old[0]:
            ids = [i for i, p in enumerate(positions) if p[0] == s]
            if not selected.intersection(ids):
                selected.add(ids[0])
            for bit in (1, 2, 4):
                if old[0][s] & bit:
                    selected.add(next(i for i in ids if positions[i][1] & bit))
        assert trace(selected) == old
        assert len(selected) <= 3*(2+3+1)
        stats['selections'] += 1
        stats['deleted'] += len(positions)-len(selected)
        stats['retained'] += len(selected)
    return dict(stats)


def chain():
    p = (((0, 'a', 0, 1),), ((0, 'a', 1, 0),))
    assert exact(p, p, LOW, HIGH) and not exact(p, p, LOW, LOW)
    r = [(0, 0, 0, p, ((0, 1, 0, p),))]
    assert not directly(r) and not profiles(r)
    r = [(0, 0, 0, p, ())]
    r.extend((0, i, 0, p, ((0, 1 << (i-1), 0, p),)*2) for i in range(1, 13))
    labels = [(0, 1 << i, 0, (1, 2)) for i in range(13)]
    assert realize(r, profiles(r), labels) == (set(range(13)), 13, 12)
    # Replacing an earlier provider by one covering more bits can
    # create a cycle if the stronger one needs the earlier one.
    r = [(0, 0, 0, p, ()), (0, 0, 4, p, ((0, 1, 0, p),))]
    assert directly(r) == {0, 1} and not directly(r[1:])
    return '13 calls for 13 roots, 12 also serving as children'


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    print('prefixes', masks())
    incidence = list(product(PTS, product(*limits())))
    for p, c in incidence:
        assert root_test(p, c) == root_offer(route(p), c)
    print('incidences', len(incidence))
    print('multi-exit', systems())
    print('first triggers', thinning())
    print(chain())
