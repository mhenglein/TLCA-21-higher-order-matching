"""Two-reader replays in suffix_copies.md. Python 3.9+."""
from collections import Counter, defaultdict
from random import Random


class History:
    """Positive tests on placements. Each site has one position per word."""
    def __init__(self, stats, labels=(0,)):
        self.stats = stats
        self.roots = (list(range(len(labels))), list(reversed(range(len(labels)))))
        self.birth = []
        self.origin = []
        self.kind = []
        self.label = []
        self.steps = 0
        self.keys = {}
        self.out = {}
        self.copies = []
        self.arity = 0
        for label in labels:
            self.make('g', label)

    def make(self, kind, label=None):
        ident = len(self.birth)
        self.birth.append(self.steps)
        self.origin.append(ident)
        self.kind.append(kind)
        self.label.append(label)
        if kind == 'g':
            self.keys[ident] = []
        return ident

    def event(self, places, labels, count, outputs):
        # Each placement is a different slot here. One event can use
        # several slots. Their emissions can disagree on the two words.
        self.steps += 1
        self.arity = max(self.arity, count, len(labels))
        sites = [self.make('p') for _ in places]
        gaps = [self.make('g', c) for c in labels]
        names = gaps + [self.make('m') for _ in range(count)]
        for (gap, index), key in zip(places, sites):
            self.keys[gap].insert(index, key)
        for t in range(2):
            assert sorted(sum(outputs[t], [])) == list(range(len(names)))
        for j, key in enumerate(sites):
            self.out[key] = tuple([names[k] for k in outputs[t][j]] for t in range(2))
        return gaps

    def display(self):
        self.parent = [{}, {}]
        self.pos = [{}, {}]
        self.marks = []
        for t in range(2):
            def visit(node, owner):
                assert node not in self.pos[t]
                self.pos[t][node] = len(self.pos[t])
                self.parent[t][node] = owner
                if self.kind[node] == 'p':
                    for child in self.out[node][t]:
                        visit(child, node)
                elif self.kind[node] == 'g':
                    for child in self.keys[node]:
                        visit(child, node)
                elif not t:
                    self.marks.append(node)

            for root in self.roots[t]:
                visit(root, None)
            assert len(self.pos[t]) == len(self.birth)

    def path(self, t, node):
        while self.parent[t][node] is not None:
            node = self.parent[t][node]
            yield node

    def top(self, gap, t, node):
        while self.parent[t][node] != gap:
            node = self.parent[t][node]
            assert node is not None
        return node

    def replay(self, gap, dest, split):
        # Cut immediately after the birth of gap. Keys with rank
        # below split go first in dest, the others go last.
        cut = self.birth[gap]
        assert self.label[dest] == self.label[gap]
        if dest != gap:
            assert all(gap in self.path(t, dest) for t in range(2))
        before = self.pos
        n = len(self.birth)
        last = self.steps
        image = list(range(n))
        for x in range(n):
            if self.birth[x] <= cut:
                continue
            self.steps = last + self.birth[x] - cut
            image[x] = self.make(self.kind[x], self.label[x])
            self.origin[image[x]] = self.origin[x]
        assert self.steps == 2*last-cut

        for key in range(n):
            if self.kind[key] == 'p' and self.birth[key] > cut:
                self.out[image[key]] = tuple([image[x] for x in o] for o in self.out[key])
        for g in range(n):
            if self.kind[g] != 'g' or g == gap:
                continue
            if self.birth[g] > cut:
                self.keys[image[g]] = [image[k] for k in self.keys[g]]
            else:
                # Every existing placement separates residual pieces at C.
                # The direct suffix keys in each such piece move to its end.
                here, tail = [], []
                for k in self.keys[g]:
                    if self.birth[k] > cut:
                        tail.append(image[k])
                    else:
                        here.extend(tail)
                        tail = []
                    here.append(k)
                self.keys[g] = here + tail
        moved = [image[k] for k in self.keys[gap]]
        assert all(k >= n for k in moved)
        self.keys[dest] = moved[:split] + self.keys[dest] + moved[split:]
        self.display()
        self.copies.append(image)
        self.stats['replays'] += 1
        self.stats['replayed calls'] += last-cut
        self.stats['moved into return'] += int(gap != dest)

        inverse = {v: i for i, v in enumerate(image) if v != i}
        for t in range(2):
            old = list(before[t])
            new = self.pos[t]
            # Stronger than the first-slot checks. Even the positions
            # of distinct placements and all earlier passive marks agree.
            assert [x for x in new if x < n] == old
            assert sorted(old, key=lambda x: new[image[x]]) == old
            assert list(dict.fromkeys(inverse.get(x, x) for x in new)) == old
            self.stats['ordered items'] += len(old)
        return image

    def lifted(self, rows, stamp):
        keep = set(rows)
        for image in self.copies[stamp:]:
            keep.update([image[x] for x in keep])
        return sorted(keep)

    def verify(self, chosen, rows, stamp):
        if not rows:
            return
        assert chosen <= {self.origin[x] for x in rows}
        lows = {x: [len(self.kind)]*2 for x in chosen}
        for r in self.marks:
            if self.origin[r] in lows:
                for t in range(2):
                    lo = lows[self.origin[r]]
                    lo[t] = min(lo[t], self.pos[t][r])
        for y in self.lifted(rows, stamp):
            assert any(i <= self.pos[0][y] and j <= self.pos[1][y]
                       for i, j in lows.values())
            self.stats['coverage checks'] += 1

    def crossed(self, rows, image):
        if not rows:
            return set()
        picks = set()
        for t in range(2):
            old = [self.pos[t][x] for x in rows]
            new = [self.pos[t][image[x]] for x in rows]
            assert max(old) < min(new) or max(new) < min(old)
            picks.add(self.origin[rows[old.index(min(old))]])
            if t == 0:
                earlier = max(new) < min(old)
            else:
                assert earlier != (max(new) < min(old))
        self.stats['mixed classes'] += 1
        self.verify(picks, rows, len(self.copies)-1)
        return picks

    def divide(self, rows, anchor, image, keep_left):
        # Compare old readings to the first copied item in the new block.
        groups = defaultdict(list)
        for r in rows:
            groups[tuple(self.pos[t][r] < self.pos[t][anchor] for t in range(2))].append(r)
        assert not groups[not keep_left, not keep_left]
        picks = self.crossed(groups[True, False], image)
        picks.update(self.crossed(groups[False, True], image))
        rem = groups[keep_left, keep_left]
        if not keep_left:
            rem = [image[x] for x in rem]
        return picks, rem

    def untied(self, g, rows):
        if not rows:
            return set()
        stamp = len(self.copies)
        keys = self.keys[g]
        idx = {k: i for i, k in enumerate(keys)}
        positions = {x: [idx[self.top(g, t, x)] for t in range(2)] for x in rows}
        assert all(i != j for i, j in positions.values())
        self.stats['different keys'] += len(rows)
        p = min(rows, key=lambda r: max(positions[r]))
        c = max(positions[p])
        selected = {self.origin[p]}
        rem = [r for r in rows if min(positions[r]) <= c]
        for split in (c, c+1):
            if not rem:
                break
            crossing = defaultdict(list)
            for r in rem:
                i, j = positions[r]
                if min(i, j) < split:
                    crossing[i < j].append(r)
            if crossing:
                image = self.replay(g, g, self.keys[g].index(keys[c]) + split - c)
                for part in crossing.values():
                    selected.update(self.crossed(part, image))
            rem = [r for r in rem if min(positions[r]) >= split]
        assert not rem and len(selected) <= 9
        self.verify(selected, rows, stamp)
        return selected

    def separate(self, rows, get_pair, labels):
        stamp = len(self.copies)
        parts = defaultdict(list)
        for x in rows:
            parts[get_pair(x)].append(x)
        chosen = set()
        for (a, b), part in parts.items():
            if a == b:
                # Treat only the originals of this sibling, then check
                # the claim on all its copies made during other descents.
                reps = self.inside(a, part, labels)
                self.verify(reps, part, stamp)
                chosen.update(reps)
        for (a, b), part in parts.items():
            if a != b:
                pending = self.lifted(part, stamp)
                assert all(get_pair(x) == (a, b) for x in pending)
                image = self.replay(a, a, len(self.keys[a]))
                chosen.update(self.crossed(pending, image))
        self.verify(chosen, rows, stamp)
        return chosen

    def inside(self, g, rows, labels):
        stamp = len(self.copies)
        assert rows and self.label[g] in labels
        best = len(self.kind)
        pending = []
        for x in sorted(rows, key=self.pos[0].get):
            if self.pos[1][x] < best:
                best = self.pos[1][x]
                pending.append(x)
        self.stats['maximal width'] = max(self.stats['maximal width'], len(pending))

        def joint(gap, mark):
            paths = []
            for t in range(2):
                path = list(self.path(t, mark))
                paths.append(set(path[:path.index(gap)]))
            return {z for z in paths[0] & paths[1] if self.kind[z] == 'g'}

        inner = set.union(*(joint(g, x) for x in pending))
        assert {self.label[z] for z in inner} <= labels
        returns = [z for z in inner if self.label[z] == self.label[g]]
        chosen = set()
        if returns:
            v = max(returns, key=self.birth.__getitem__)
            first = self.keys[g][0]
            image = self.replay(g, v, 0)
            take, pending = self.divide(pending, image[first], image, True)
            chosen.update(take)
            image = self.replay(g, v, len(self.keys[g]))
            take, pending = self.divide(pending, image[first], image, False)
            chosen.update(take)
            g = image[v]
            assert pending
        smaller = labels - {self.label[g]}
        assert all(self.label[z] in smaller for x in pending for z in joint(g, x))
        tied = defaultdict(list)
        untied = []
        for x in pending:
            k, h = (self.top(g, t, x) for t in range(2))
            if k == h:
                tied[k].append(x)
            else:
                untied.append(x)
        start = len(self.copies)
        if tied:
            key = next(k for k in self.keys[g] if k in tied)
            lower = []
            for r in tied[key]:
                if self.birth[r] == self.birth[key]:
                    chosen.add(self.origin[r])
                else:
                    lower.append(r)
            chosen.update(self.separate(lower, lambda r: tuple(
                self.top(key, t, r) for t in range(2)), smaller))
        chosen.update(self.untied(g, self.lifted(untied, start)))
        assert len(chosen) <= bound(self.arity, len(labels))
        self.verify(chosen, rows, stamp)
        return chosen

    def solve(self):
        self.display()
        rows = list(self.marks)
        labels = set(self.label[g] for g in self.keys)
        chosen = self.separate(rows, lambda x: tuple(
            self.top(None, t, x) for t in range(2)), labels)
        l = len(self.roots[0])
        assert len(chosen) <= l*bound(self.arity, len(labels)) + 2*l*(l-1)
        self.stats['histories'] += 1
        self.stats['marks after all copies'] += len(self.marks)
        self.stats['original marks'] += len(rows)
        self.stats['largest number of reps'] = max(
            self.stats['largest number of reps'], len(chosen))
        return chosen


def bound(a, m):
    answer = 0
    for _ in range(m):
        answer = 17 + a + 2*a*(a-1) + a*answer
    return answer

def nested(stats, n):
    h = History(stats)
    x, = h.event([(0, 0)], [1], 0, ([[0]], [[0]]))
    for _ in range(n):
        x, = h.event([(x, 0)], [1], 1, ([[0, 1]], [[1, 0]]))
    picks = h.solve()
    assert len(picks) <= 3


def two_siblings(stats):
    h = History(stats)
    x, y = h.event([(0, 0)], [1, 1], 0, ([[0, 1]], [[1, 0]]))
    for _ in range(4):
        x, y = h.event([(x, 0), (y, 0)], [1, 1], 2,
                       ([[0, 2], [1, 3]], [[2, 0], [3, 1]]))
    h.solve()


def random_trial(stats, rng):
    count = rng.randint(1, 2)
    h = History(stats, tuple(range(count)))
    for i in range(6):
        available = list(h.keys)
        k = rng.randint(1, min(3, len(available)))
        places = [(g, rng.randrange(len(h.keys[g])+1))
                  for g in rng.sample(available, k)]
        labels = [rng.randrange(3) for _ in range(rng.randint(1, 2))]
        marks = rng.randint(1, 2)
        order = list(range(marks+len(labels)))
        out = []
        for t in range(2):
            tracks = [[] for j in range(k)]
            rng.shuffle(order)
            for name in order:
                tracks[rng.randrange(k)].append(name)
            out.append(tracks)
        h.event(places, labels, marks, out)
    h.solve()


def extra_reader():
    # The index s is moved to v, while also keeping it in g.
    # The index r is in a separate gap between d and g.
    words = ['rgvs', 'rgvs', 'dvrgs']
    before = [''.join(c for c in w if c in 'rs') for w in words]
    after = [''.join(dict.fromkeys(c for c in w.replace('v', 's') if c in 'rs'))
             for w in words]
    assert before == ['rs', 'rs', 'rs'] and after == ['rs', 'rs', 'sr']
    print('extra reader', before, after)


def controls():
    extra_reader()
    stats = Counter()
    for n in range(1, 81):
        nested(stats, n)
    two_siblings(stats)
    print("nested and sibling tests", dict(stats))
    stats.clear()
    rng = Random(210059)
    for _ in range(1000):
        random_trial(stats, rng)
    print("random tests", dict(stats))


if __name__ == '__main__':
    controls()
