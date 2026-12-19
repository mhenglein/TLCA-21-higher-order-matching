"""Exercise the recursion of Prop. 47.2 on changing physical lists.

Use an abstract change of lists with explicit ancestor maps. The independent
test at each return uses the *current* unreduced lists, all assigned targets
and a single initial identity per target. No representation of lambda terms
or algorithm for manufacturing the requested changes is assumed. Python 3.9+.
"""
from collections import Counter
from itertools import combinations
from random import Random
from threshold_rows import count, options


class Display:
    def __init__(self, words, rng, totals):
        self.words = words
        self.source = {x: None for x in words[0]}
        self.live = set(self.source)
        self.rng, self.stats = rng, totals

    def trace(self, x, stage):
        while x not in stage:
            x = self.source[x]
            assert x is not None
        return x

    def change(self, group, axes):
        # One pair of layouts. Use a separate region per coordinate on
        # an initial segment. If possible use a common tail after a row
        # that precedes every tail row. This forces predecessor choices.
        chosen = list(axes)
        k = len(chosen)
        full = [[x for x in self.words[i] if x in group] for i in chosen]
        assert all(set(w) == group and len(w) == len(group) for w in full)
        common_tail = set(full[0][1:]) if all(w[0] == full[0][0] for w in full) else set()
        leaf = [{x: "tail" if x in common_tail else i for x in w}
                for i, w in enumerate(full)]

        # Also split a bystander. It may belong to a processed class,
        # or it may lose a piece before its subset is considered.
        outside = sorted(self.live-group)
        other = {self.rng.choice(outside)} if outside else set()
        stage = self.live.copy()
        copies = {}
        for x in sorted(group | other):
            n = k if x in group else 2
            copies[x] = list(range(len(self.source), len(self.source)+n))
            self.source.update(dict.fromkeys(copies[x], x))
            self.live.remove(x)
            self.live.update(copies[x])
        self.stats["changes"] += 1
        self.stats["bystander splits"] += len(other)
        for i, w in enumerate(self.words):
            first, late = [], []
            for x in w:
                if x not in copies:
                    first.append(x)
                    continue
                parts = copies[x]
                g = (chosen.index(i) if x in group and i in axes and x not in common_tail
                     else self.rng.randrange(len(parts)))
                first.append(parts[g])
                for h, p in enumerate(parts):
                    if h != g and self.rng.randrange(3):
                        late.append(p)
            self.rng.shuffle(late)
            out = first + late
            assert list(dict.fromkeys(self.trace(x, stage) for x in out)) == w
            self.words[i] = out

        raw = [[(self.source[y], y) for y in self.words[i] if self.source[y] in group]
               for i in chosen]
        rows = [(x, y) for x in sorted(group) for y in copies[x]]
        bins, stats = options(full, raw, leaf, rows)
        assert stats is not None
        self.stats.update(stats)
        assert len(bins) <= k*(k+1)
        return {key: {y: w for (_, y), w in bucket} for key, bucket in bins.items()}

    def verify(self, group, axes, entry, assign):
        # Read the current lists directly. Neither the chosen leaf nor
        # the dropped coordinate nor any old minimum is used here.
        targets = {x for x in self.live if self.trace(x, entry) in group}
        assert set(assign) == targets and set(assign.values()) <= group
        for i in axes:
            seen = set()
            for v in self.words[i]:
                seen.add(self.trace(v, entry))
                if v in targets:
                    assert assign[v] in seen
                    self.stats["visible comparisons"] += 1
        self.stats["assignments"] += len(assign)

    def solve(self, group, axes):
        entry = self.live.copy()
        k = len(axes)
        assert group and all(group <= set(self.words[i]) for i in axes)
        if k <= 1:
            z = next(x for x in self.words[axes[0]] if x in group) if k else min(group)
            out = dict.fromkeys(group, z)
            self.stats["empty tasks"] += not k
        else:
            classes = self.change(group, axes)
            division = self.live.copy()
            assigned, unchanged = {}, {}
            for (h, _), bucket in classes.items():
                remaining = axes[:h]+axes[h+1:]
                for size in reversed(range(k)):
                    for subset in combinations(remaining, size):
                        members = {v for v in self.live if self.trace(v, division) in bucket
                                   and tuple(i for i in remaining if v in self.words[i]) == subset
                                   and not self.covered(v, assigned)}
                        if not members:
                            continue
                        smaller = self.solve(members, subset)
                        for v, rep in smaller.items():
                            u = self.trace(rep, division)
                            assert not self.covered(v, assigned)
                            assigned[v] = bucket[u]
                            unchanged[v] = (axes[h], self.source[u])
                            self.stats["predecessor"] += self.source[u] != bucket[u]
            out = {}
            first = []
            for i in range(len(self.words)):
                places = {}
                for pos, v in enumerate(self.words[i]):
                    places.setdefault(self.trace(v, entry), pos)
                first.append(places)
            for v in self.live:
                if self.trace(v, entry) in group:
                    y = v
                    while y not in assigned:
                        y = self.source[y]
                        assert y is not None
                    self.stats["later descendants"] += y != v
                    out[v] = assigned[y]
                    i, keep = unchanged[y]
                    if v in self.words[i] and self.words[i].index(v) < first[i][keep]:
                        self.stats["wrong if unchanged"] += 1
        self.verify(group, axes, entry, out)
        assert len(set(out.values())) <= count(k, len(self.words)+1)
        return out

    def covered(self, v, assigned):
        while v is not None:
            if v in assigned:
                return True
            v = self.source[v]
        return False


if __name__ == "__main__":
    totals, rng = Counter(), Random(210472)
    for k in (2, 3, 4):
        for i in range(24):
            words = [rng.sample(range(4), 4) for _ in range(k)]
            if i % 2:
                words = [[4]+w for w in words]
            d = Display(words, rng, totals)
            d.solve(d.live.copy(), tuple(range(k)))
    assert all(totals[x] for x in ("predecessor", "bystander splits", "later descendants",
                                   "empty tasks", "mixed", "lost", "wrong if unchanged"))
    print("72 recursive tasks,", dict(sorted(totals.items())))
