"""Backward search from flat.md. Examples use two letters and two ports.

Python 3.9, no packages. The solver saturates. A check budget raises an
exception and never gives a negative answer.
"""
from itertools import product
from graph import predicate, printed, query
from crossing import iterative
from replay import normal, ROW


def flags(word):
    return frozenset((l, a) for l, on in word for a in on)


def le(s, t):
    if s[0] != t[0] or len(s[1]) > len(t[1]) or flags(s[1]) != flags(t[1]):
        return False
    stream = iter(t[1])
    return all(c in stream for c in s[1])


def add(basis, s):
    if any(le(t, s) for t in basis):
        return False
    basis[:] = [t for t in basis if not le(s, t)]
    basis.append(s)
    return True


def above(s, basis):
    return any(le(t, s) for t in basis)


def insert(w, i, x):
    return w[:i] + (x,) + w[i:]


def subsets(values):
    for bits in product((False, True), repeat=len(values)):
        yield frozenset(v for v, on in zip(values, bits) if on)


class Flat:
    # State = (set of met requests, tuple of (letter, flagged ports)).
    # Links are triples (sender letter, port, receiver letter). No others.
    def __init__(self, alphabet, links, need, requests, tests):
        self.alphabet = tuple(alphabet)
        self.enabled = {d: sorted(set((l, a) for u, a, l in links if u == d))
                        for d in alphabet}
        self.need = sorted(set(need))
        self.hit = {d: frozenset(i for i, q in enumerate(requests) if d in q)
                    for d in alphabet}
        self.goal = (frozenset(range(len(requests))), ())
        self.tests = tests
        for selected, body, prog, mark, default in tests:
            if any(seq for table in prog for seq in table):
                raise ValueError("a G list is nonempty")
        self.trials = 0

    def allows(self, d, gap, anchor):
        # Old index i sorts as 2*i. Inserted d sorts as 2*gap-1.
        for selected, body, prog, mark, default in self.tests:
            if d not in selected:
                continue
            events = [(2*i, body[l].index(a), mark[a])
                      for (l, a), i in anchor.items()
                      if a in body[l] and mark[a] in ('+', '-')]
            if mark[-1] in ('+', '-'):
                events.append((2*gap - 1, 0, mark[-1]))
            if min(events, default=(0, 0, default))[-1] != '+':
                return False
        return True

    def steps(self, s, letters=None):
        met, w = s
        for d in self.alphabet if letters is None else letters:
            keys = self.enabled[d]
            options = [[None] + [i for i, (z, _) in enumerate(w) if l == z]
                       for l, a in keys]
            for choices in product(*options):
                anchor = {p: i for p, i in zip(keys, choices) if i is not None}
                for gap in range(len(w) + 1):
                    self.trials += 1
                    if self.trials > 180_000:
                        raise RuntimeError("example budget exceeded")
                    if not self.allows(d, gap, anchor):
                        continue
                    # retain only flags strictly before the anchor
                    old = {(l, a): i for i, (l, on) in enumerate(w) for a in on
                           if i < anchor.get((l, a), len(w))}
                    for p in self.need:
                        if p[0] == d and old.get(p, len(w)) >= gap:
                            old[p] = -1
                    sites = tuple((i, l) for i, (l, _) in enumerate(w))
                    result = tuple((z, frozenset(a for (l, a), j in old.items() if j == i))
                                   for i, z in insert(sites, gap, (-1, d)))
                    yield (met | self.hit[d], result), (d, gap, anchor)

    def predecessors(self, t):
        # Retain symbols for t except possibly the inserted one.
        # Add at most one position of the right letter per flag and anchor.
        met, w = t
        target = tuple(l for l, _ in w)
        for d in self.alphabet:
            if not self.hit[d] <= met:
                continue
            words = {target}
            for i, z in enumerate(target):
                if z == d:
                    words.add(target[:i] + target[i+1:])
            for l, a in self.need + self.enabled[d]:
                words |= {insert(v, i, l) for v in words for i in range(len(v)+1)}
            for v in sorted(words, key=lambda v: (len(v), v)):
                options = [[None]+[i for i, z in enumerate(v) if z == l]
                           for l, a in self.need]
                for bits in product(*options):
                    old = tuple((z, frozenset(a for (l, a), j in zip(self.need, bits)
                                              if i == j)) for i, z in enumerate(v))
                    # The new record is met for any of these old records.
                    s = (met - self.hit[d], old)
                    if any(le(t, u) for u, _ in self.steps(s, [d])):
                        for possible in subsets(tuple(self.hit[d])):
                            yield s[0] | possible, old

    def solve(self):
        start = frozenset(), ()
        stages = [[self.goal]]
        done = set()
        while not above(start, stages[-1]):
            basis = list(stages[-1])
            changed = False
            for t in stages[-1]:
                if t in done:
                    continue
                done.add(t)
                for s in self.predecessors(t):
                    if add(basis, s):
                        changed = True
            if not changed:
                return None
            stages.append(basis)
        s, path = start, []
        for basis in reversed(stages[:-1]):
            s, step = next((u, move) for u, move in self.steps(s) if above(u, basis))
            path.append(step)
        assert le(self.goal, s)
        return path


def model_from(path):
    labels = tuple(d for d, _, _ in reversed(path))
    vis = []
    edges = [[[], []] for _ in labels]
    for i, (d, gap, anchors) in enumerate(path):
        j = len(labels) - i - 1
        for (l, a), pos in anchors.items():
            for z in vis[pos:]:
                if labels[z] == l:
                    edges[z][a].append(j)
        vis.insert(gap, j)
    return labels, edges, tuple(vis)


def check(model, links, need, requests, tests):
    labels, edges, vis = model
    assert all(any(l in req for l in labels) for req in requests)
    for i, (l, lists) in enumerate(zip(labels, edges)):
        for a, xs in enumerate(lists):
            assert xs or (l, a) not in need
            assert all(j < i and (labels[j], a, l) in links for j in xs)
    t = printed(model)
    for test in tests:
        assert predicate(model, test)
        row = query(t, test)
        assert iterative(row) and normal(row) == normal(ROW)


def examples():
    nil = (((), ()), ((), ()))
    reach_a = ((0,), ((), (0,)), nil, ('+', None, ''), '-')
    reach_b = ((0,), ((), (1,)), nil, (None, '+', ''), '-')
    later_in_v = ((0,), ((), (0,)), nil, ('-', None, '+'), '-')
    earlier_in_v = ((0,), ((), (0,)), nil, ('+', None, '-'), '-')
    strict_a = ((0,), ((), (1, 0)), nil, ('+', '-', ''), '-')
    strict_b = ((0,), ((), (0, 1)), nil, ('-', '+', ''), '-')
    weak_a = ((0,), ((), (0, 1)), nil, ('+', '-', ''), '-')
    reverse = ((1,), ((0,), ()), nil, ('+', None, ''), '-')
    one = [(0, 0, 1)]
    two = one + [(0, 1, 1)]
    both = one + [(1, 0, 0)]
    a = [(1, 0)]
    req = [(1,)]
    src = [(0,)]
    exists = [reach_a, reach_b]
    yield [], [], [], [], 0
    yield [], [], req, [], 1
    yield [], a, req, [], None
    yield one, a, req, [reach_a, later_in_v], 2
    yield one, a, req, [reach_a, earlier_in_v], 2
    yield one, a, req, [later_in_v, earlier_in_v], None
    yield both, [(1, 0), (0, 0)], req, [], None
    yield both, [], src, [reach_a, reverse], None
    yield two, [], src, exists + [weak_a], 2
    yield two, [], src, exists + [strict_a], 3
    yield two, [], src, exists + [strict_a, strict_b], None
    yield two, [(1, 1)], req, exists + [strict_a], None


def counterexample():
    empty = ((), ())
    labels = (0, 1, 1, 0)
    vis = (0, 1, 2, 3)
    # d and w use the same letter. Only w has a b edge.
    test = ((0,), ((1,), ()), (empty, ((), (0,))), ('-', None, None), '+')
    for x, ok in [((), True), ((0,), False)]:
        graph = labels, (empty, ((0,), ()), (x, ()), ((), (2,))), vis
        assert predicate(graph, test) == ok
        row = query(printed(graph), test)
        assert iterative(row) == (normal(row) == normal(ROW)) == ok
    try:
        Flat((0, 1), [], [], [], [test])
    except ValueError as ex:
        assert "nonempty" in str(ex)
    else:
        raise AssertionError("non-flat input accepted")


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    yes = no = 0
    for i, (links, need, requests, tests, n) in enumerate(examples()):
        solver = Flat((0, 1), links, need, requests, tests)
        path = solver.solve()
        assert (None if path is None else len(path)) == n, (i, path, n)
        if path is not None:
            yes += 1
            check(model_from(path), links, need, requests, tests)
        else:
            no += 1
        print(i + 1, n, solver.trials)
    counterexample()
    print('PASS:', yes, 'positive flat cases,', no, 'negative fixed points,',
          'two nested cases in two evaluators')


if __name__ == '__main__':
    main()
