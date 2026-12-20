"""Sections 44 and 47. Consecutive tasks in one changing physical display.

Use the local task model in supply_classes. Give each original mark a
separate reservation and a further proof with its own position. Check
all old comparisons after every change, including effects on other
groups, and sweep all prefixes of sampled joins. This assumes local
supply, eligibility and admissibility. Python 3.9+.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial
from random import Random

from supply_classes import Display


def price(k, r):
    # Independent integer calculation, including the empty subset.
    d = [1, 1]
    for i in range(2, k+1):
        d.append(i*r*sum(comb(i-1, j)*d[j] for j in range(i)))
        assert d[-1] <= factorial(i)*(2*r)**(i-1)
    return d[:k+1]


def shuffled_triples(n, rng):
    # 3j, 3j+1, 3j+2 stand for further position, root and mark.
    # Keep this order for each j, otherwise choose independently.
    xs = [0]*n
    result = []
    for _ in range(3*n):
        j = rng.choice([h for h in range(n) if xs[h] < 3])
        result.append(3*j+xs[j])
        xs[j] += 1
    return result


class Check(Display):
    def __init__(self, words, rng, stats, groups):
        super().__init__(words, rng, Counter())
        self.start = self.live.copy()
        self.words0 = [tuple(w) for w in words]
        self.all_stats = stats
        self.group = groups
        self.assigned = {}
        self.paid = set()

    def choice(self, v):
        while v is not None:
            if v in self.assigned:
                return self.assigned[v]
            v = self.source[v]
        return None

    def audit(self):
        # Direct readback. No intermediate minima or stored thresholds.
        for expected, word in zip(self.words0, self.words):
            first = {}
            for pos, v in enumerate(word):
                x = self.trace(v, self.start)
                first.setdefault(x, pos)
                if x % 3 == 2:
                    w = self.choice(v)
                    if w is not None:
                        assert self.group[w] == self.group[x]
                        assert first[w-2] < first[w-1] < first[w] <= pos
                        self.all_stats["assigned comparisons"] += 1
            assert tuple(first) == expected
            for x in self.group:
                assert first[x-2] < first[x-1] < first[x]
                self.all_stats["old certificates"] += 1

    def change(self, group, axes):
        before = {v: self.choice(v) for v in self.live}
        out = super().change(group, axes)
        for v in before.keys() - self.live:
            if before[v] is not None:
                self.all_stats["reopened assigned families"] += 1
        self.audit()
        self.all_stats["changes"] += 1
        return out

    def lose_copy(self, g):
        # In a bystander group keep every first but remove every
        # reading of one extra copy. Its payment is still mandatory.
        v = min(v for v in self.live if self.group.get(self.trace(v, self.start)) == g)
        assert self.choice(v) is None
        a = len(self.source)
        self.source.update({a: v, a+1: v})
        self.live.remove(v)
        self.live.update((a, a+1))
        self.words = [[a if x == v else x for x in w] for w in self.words]
        self.all_stats["changes"] += 1
        self.audit()

    def finish(self, g, bound):
        pieces = tuple(range(len(self.words)))
        visited = set()
        paid = set()
        for k in range(len(pieces), -1, -1):
            for subset in combinations(pieces, k):
                here = {v for v in self.live if self.group.get(
                    self.trace(v, self.start)) == g and self.choice(v) is None
                    and tuple(i for i in pieces if v in self.words[i]) == subset}
                if not here:
                    continue
                assert subset not in visited
                visited.add(subset)
                answer = self.solve(here, subset)
                roots = set()
                for v, rep in answer.items():
                    assert rep in here and self.choice(v) is None
                    self.assigned[v] = self.trace(rep, self.start)
                    roots.add(self.assigned[v])
                    self.all_stats["reassignments"] += self.assigned[v] != self.trace(v, self.start)
                assert len(roots) <= bound[k]
                paid.update(roots)
                self.all_stats["tasks"] += 1
                self.all_stats["proper subgroups"] += len(subset) < len(pieces)
                self.all_stats["invisible tasks"] += not subset
                self.audit()
                # A later split can affect any other group or reservation.
        assert all(self.choice(v) is not None for v in self.live
                   if self.group.get(self.trace(v, self.start)) == g)
        assert len(visited) <= 2**len(pieces)
        assert len(paid) <= 2**len(pieces)*max(bound)
        self.paid.update(paid)

    def joins(self):
        # A whole-word reservation may be earlier on a different piece.
        # Test all prefixes by maintaining the seen firsts.
        for order in permutations(range(len(self.words))):
            seen = {}
            for step, i in enumerate(order):
                for v in self.words[i]:
                    x = self.trace(v, self.start)
                    if x % 3 == 2:
                        w = self.choice(v)
                        assert w in self.paid and w-2 in seen and w-1 in seen
                        assert w in seen or w == x
                        self.all_stats["earlier piece"] += seen[w-1] < step
                        self.all_stats["payments"] += 1
                    seen.setdefault(x, step)
                    self.all_stats["joined prefixes"] += 1


def trial(rng, k, sizes, totals):
    groups = [g for g, size in enumerate(sizes) for _ in range(size)]
    # The final mark is a bounded birth whose root is fixed throughout.
    n = len(groups)+1
    tags = {3*j+2: g for j, g in enumerate(groups+[-1])}
    d = Check([shuffled_triples(n, rng) for _ in range(k)], rng, totals, tags)
    terminal = 3*n-1
    d.assigned[terminal] = terminal
    d.paid.add(terminal)
    bound = price(k, k+1)
    for index, g in enumerate(rng.sample(range(len(sizes)), len(sizes))):
        if index == 1:
            d.lose_copy(g)
        d.finish(g, bound)
    d.audit()
    assert len(d.paid) <= 1+len(sizes)*2**k*max(bound)
    assert all(d.choice(v) in d.paid for v in d.live
               if d.trace(v, d.start) in tags)
    d.joins()
    totals["histories"] += 1
    totals["retained"] += len(d.paid)
    totals["original"] += n


def arithmetic():
    checks = 0
    for b in range(1, 17):
        for u in range(b, 2*b+3):
            peak = max(price(b, u))
            assert peak <= (2*b*u)**b
            assert b+b*2**b*peak <= (u+8)**(6*u+6)
            checks += 1
    assert 256+16+4+8+24+4+40+32 == 384
    return checks


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    totals, rng = Counter(), Random(214447)
    for k in (2, 3, 4):
        for j in range(16):
            trial(rng, k, (2, 3, 5+j % 2), totals)
    assert all(totals[k] for k in ("reopened assigned families", "proper subgroups",
                                    "invisible tasks", "reassignments", "earlier piece"))
    print(arithmetic(), "integer checks", dict(sorted(totals.items())))


if __name__ == "__main__":
    main()
