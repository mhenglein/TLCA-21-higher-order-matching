"""Nested, two-sign enabling displays in §17. Python 3.9+.

Test the order argument given the single-production and connector rules.
Each colour has fixed controls and an entire smaller-stage demand.
A demanded key can have several uses, on the same activation.
We do not test how the passing scripts get admitted.
"""
from collections import Counter
from itertools import product
from random import Random

from runs import EDGES, connector

PLUS, MINUS = 1, -1


def palette(depth, rng):
    """Permit repeated colours on either side and ties within one key."""
    rows = {}
    for stage in range(1, depth + 1):
        for i in range(3):
            def keys():
                if stage == 1:
                    return ()
                return tuple(((stage-1, rng.randrange(3)), rng.randint(1, 3))
                             for _ in range(rng.randint(1, 2)))
            rows[stage, i] = rng.randrange(len(EDGES)), (keys(), keys())
    return rows


class Path:
    def __init__(self, rows, stats):
        self.rows = rows
        self.stats = stats
        self.steps = []
        self.control = 0

    def connect(self, target):
        for e in connector(self.control, target):
            src, self.control = EDGES[e]
            assert src == (EDGES[self.steps[-1]][1] if self.steps else 0)
            self.steps.append(e)
            self.stats['connectors'] += 1
        assert self.control == target

    def supply(self, display, end):
        pos, neg = display
        times, private = {}, {}

        def enable(sign, i, key):
            colour, uses = key
            e, need = self.rows[colour]
            start = len(self.steps)
            assert all(v[0] < colour[0] for seq in need for v, _ in seq)
            self.supply(need, EDGES[e][0])
            private[sign, i] = range(start, len(self.steps))

        def activate(sign, i, key):
            colour, uses = key
            e, need = self.rows[colour]
            self.connect(EDGES[e][0])
            t = len(self.steps)
            self.steps.append(e)
            self.control = EDGES[e][1]
            times[sign, i] = t
            self.stats['activations'] += 1
            self.stats['extra uses'] += uses-1
            if t > private[sign, i].stop:
                self.stats['delayed'] += 1
            if need[0] and need[1]:
                self.stats['both prerequisites'] += 1

        for i, key in enumerate(pos):
            enable(PLUS, i, key)
            activate(PLUS, i, key)
        for i, key in enumerate(neg):
            enable(MINUS, i, key)
        for i in reversed(range(len(neg))):
            activate(MINUS, i, neg[i])
        self.connect(end)

        # All times refer to one physical path. A negative reading sees
        # decreasing time. Check every earlier event of each private path,
        # not just its own displayed keys.
        assert len(set(times.values())) == len(times)
        for (sign, i), t in times.items():
            for (other, j), r in times.items():
                if other == sign:
                    assert (other*r < sign*t) == (j < i)
                else:
                    assert other*r < other*t
                for v in private[sign, i]:
                    assert v < t
                    if other == PLUS and sign == PLUS and j >= i:
                        continue  # only the strict earlier positive prefix
                    assert other*r < other*v
                    self.stats['strict tests'] += 1


def main():
    rng, stats = Random(210017), Counter()
    for depth in range(1, 6):
        rows = palette(depth, rng)
        for a, b, end in product(range(4), range(4), range(3)):
            def keys(k):
                return tuple(((depth, rng.randrange(3)), rng.randint(1, 3))
                             for _ in range(k))
            path = Path(rows, stats)
            path.supply((keys(a), keys(b)), end)
            current = 0
            for e in path.steps:
                origin, target = EDGES[e]
                assert origin == current
                current = target
            assert current == end
            stats['displays'] += 1

    # If each negative key instead gets its private path immediately
    # before use, a later prerequisite can beat a visible negative key.
    first, late_premise, second = 0, 1, 2
    assert -second < -late_premise < -first
    assert stats['displays'] == 240
    assert all(stats[k] for k in ('both prerequisites', 'strict tests',
                                  'extra uses', 'delayed'))
    print(dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
