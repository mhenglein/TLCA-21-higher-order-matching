"""Finite controls for saved_words.md, Python 3.9+."""
from collections import Counter
from itertools import permutations, product
from random import Random


def snapshots():
    # A point can be represented by a union of old and recent sites.
    # At S include all old constituents and none of the new ones.
    counts = Counter()
    for old in permutations('abc'):
        for earlier_prefix in range(4):
            for choice in product('xy-', repeat=5):
                alias = dict(zip('abcde', choice))
                later = old[:1] + ('d',) + old[1:2] + ('e',) + old[2:]

                def read(seq):
                    return list(dict.fromkeys(alias[g] for g in seq if alias[g] != '-'))

                start = read(old)
                saved_prefix = read(old[:earlier_prefix])
                assert saved_prefix == start[:len(saved_prefix)]
                if read(later) != start:
                    counts['changed list'] += 1
                for key in 'xy':
                    gains = key in read(later) and key not in start
                    counts['gained point'] += gains
                    counts['snapshots'] += 1
                if start:
                    winner = next(g for g in old if alias[g] == start[0])
                    assert (old.index(winner) < earlier_prefix) == bool(saved_prefix)
    print('saved readings', dict(sorted(counts.items())))


def pieces():
    # q is the selected reference, m the new debt next to it. A second
    # reading of q comes from a piece not giving this debt. The prospective
    # payer selects s. Other copies of q can come from a later alias.
    counts = Counter()
    for unrelated in permutations('qsu'):
        for actual in permutations('qsu'):
            for i, j in product(range(4), repeat=2):
                for order in product('AB', repeat=3):
                    for alias in (False, True):
                        words = []
                        for x in order:
                            if x == 'A':
                                words.append([(g, False) for g in unrelated[:i]])
                            else:
                                w = []
                                for g in actual[:j]:
                                    w.append(('q' if g == 'u' and alias else g, False))
                                    if g == 'q':
                                        w.append(('m', True))
                                words.append(w)
                        seq = [g for w in words for g, _ in w]
                        # A projected q after aliasing is tested even if the
                        # old q was lost. This only strengthens the condition.
                        needed = []
                        off = 0
                        for x, w in zip(order, words):
                            visible = [g for g, _ in w]
                            if x == 'B' and 'q' in visible:
                                needed.append(off + visible.index('q'))
                            off += len(w)
                        assert 'm' not in seq or needed
                        ok = not needed or ('s' in seq and seq.index('s') < min(needed))
                        direct = 'm' not in seq or ('s' in seq and seq.index('s') < seq.index('m'))
                        assert not ok or direct
                        counts['comparisons'] += 1
                        if not alias:
                            assert ok == direct
                            counts['exact'] += 1
                        counts['alias conservative'] += direct and not ok
                        if needed and ok and seq.index('q') < seq.index('s'):
                            counts['whole word too strong'] += 1
    print('per piece', dict(sorted(counts.items())))


def crossing():
    rng = Random(210057)
    stats = Counter()
    for _ in range(3000):
        readers = range(rng.randrange(2, 6))
        msize = rng.randrange(2, 7)
        original = []
        at = []
        for _ in readers:
            # Every family member emits its mark on this word, just
            # before its reservation qi. No pairing across distinct
            # members is required when the paths are joined later.
            events = [g for i in range(msize) for g in [('m', i), ('q', i)]]
            rng.shuffle(events)
            for i in range(msize):
                a, b = events.index(('m', i)), events.index(('q', i))
                if b < a:
                    events[a], events[b] = events[b], events[a]
            at.append(next(i for k, i in events if k == 'q'))
            original.append([events])
        stats['mixed triggers'] += len(set(at)) > 1
        # Each piece retains its initial reader and order. Allow
        # arbitrary repetitions, dropping parts by prefix only.
        active = [[(t, piece) for piece in original[t]] for t in readers]
        bit_charges = set()
        actual_charges = {i: set() for i in range(msize)}
        for stage in range(3):
            following = []
            for t in readers:
                joined = []
                for ref in rng.choices(readers, k=rng.randrange(1, 4)):
                    joined.extend(active[ref])
                # Some joins require membership even if the entire
                # word will be lost in the next scan.
                if any(('q', at[src]) in w for src, w in joined):
                    bit_charges.add((stage, t))
                for src, w in joined:
                    for role, i in w:
                        if role == 'm':
                            actual_charges[i].add((stage, t))
                budget = rng.randrange(1 + sum(len(w) for src, w in joined))
                dest = []
                for src, w in joined:
                    cut = w[:budget]
                    if cut:
                        dest.append((src, cut))
                        budget -= len(cut)
                following.append(dest)
            active = following
        assert bit_charges <= set.union(*actual_charges.values())
        stats['charges'] += len(bit_charges)
        for word in active:
            seen = []
            deadlines = []
            for src, w in word:
                for g in w:
                    if g == ('q', at[src]):
                        deadlines.append(len(seen))
                        assert ('m', at[src]) in seen
                    seen.append(g)
            # Pick a legal reservation of each original child payer
            # strictly before its old marks if present. Union across
            # the child family. Integer positions are scaled by two.
            child = []
            for i in range(msize):
                if ('m', i) in seen:
                    child.append(rng.randrange(2*seen.index(('m', i))+1))
                elif rng.randrange(2):
                    child.append(rng.randrange(2*len(seen)+1))
            assert not deadlines or min(child) < 2*min(deadlines)+1
            stats['crossing deadlines'] += len(deadlines)
    print('family unions', dict(sorted(stats.items())))


if __name__ == '__main__':
    snapshots()
    pieces()
    crossing()
