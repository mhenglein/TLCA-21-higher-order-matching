"""First visits to gaps, traversal.md. Small backward decisions, no packages."""
from itertools import product
from flat import check

V = (-1, -1)


def subseq(s, t):
    if s[:3] != t[:3] or len(s[3]) > len(t[3]):
        return False
    stream = iter(t[3])
    return all(v in stream for v in s[3])


def include(basis, s):
    if any(subseq(t, s) for t in basis):
        return False
    basis[:] = [t for t in basis if not subseq(s, t)]
    basis.append(s)
    return True


def powerset(s):
    seq = sorted(s)
    return [frozenset(x for x, on in zip(seq, bits) if on)
            for bits in product((0, 1), repeat=len(seq))]


def make(met, dormant, word):
    return frozenset(met), frozenset(dormant), frozenset(k for k, flag in word if flag), tuple(word)


def event_order(first):
    return [event for event, i in sorted(first.items(), key=lambda z: z[1])]


class Walk:
    def __init__(self, body, progress, links, need, requests, tests):
        self.cmd = tuple(progress) + (body,)
        self.m = len(progress)
        self.letters = range(len(body))
        self.links, self.need = set(links), set(need)
        self.hit = [frozenset(i for i, req in enumerate(requests) if d in req) for d in self.letters]
        self.goal = make(range(len(requests)), (), ())
        self.start = make((), (), [(V, False)])
        self.tests = tests
        self.trials = 0
        kinds = {V} | {(d, a) for table in self.cmd for d in self.letters for a in table[d]}
        self.alphabet = [(k, flag) for k in sorted(kinds)
                         for flag in ((False, True) if k in self.need else (False,))]

    def allowed(self, d, k):
        l, a = k
        return (d, a, l) in self.links

    def places(self, d, word):
        opts = [[None] for _ in range(self.m)] + [[]]
        for i, (k, _) in enumerate(word):
            if k == V or self.allowed(d, k):
                opts[k[1]].append(i)
        for chosen in product(*opts):
            yield {a: g for a, g in enumerate(chosen) if g is not None}

    def legal(self, d, first):
        for selected, actions, default in self.tests:
            if d in selected and next((actions[a] for a in event_order(first)
                                        if actions[a] in ('+', '-')), default) != '+':
                return False
        return True

    def split(self, first, i, d, k):
        if k == V:
            return i == first[self.m]
        return self.allowed(d, k) and k[1] in first and i >= first[k[1]]

    def step(self, s, d, first):
        met, asleep, _, w = s
        opened = {}
        for q in event_order(first):
            for a in self.cmd[q][d]:
                opened.setdefault((d, a), first[q])
        asleep = {k for k in asleep if not self.allowed(d, k)}
        asleep.update(k for k in self.need if k[0] == d and k not in opened)
        flags = set()
        out = []

        def put(k, pin):
            out.append((k, pin and k not in flags))
            if pin:
                flags.add(k)

        for i, (k, flag) in enumerate(w):
            if self.split(first, i, d, k):
                put(k, False)
                for key, pos in opened.items():
                    if i == pos:
                        put(key, key in self.need)
                put(k, False)
            else:
                put(k, flag)
        return make(met | self.hit[d], asleep, out)

    def moves(self, s, letters=None):
        for d in self.letters if letters is None else letters:
            for first in self.places(d, s[3]):
                self.trials += 1
                if self.trials > 200_000:
                    raise RuntimeError('bounded check exhausted')
                if self.legal(d, first):
                    yield self.step(s, d, first), (d, first)

    def predecessors(self, t):
        met = t[0]
        for d in self.letters:
            if not self.hit[d] <= met:
                continue
            opt = {p for _, p, _ in self.links if any(k[1] == p and self.allowed(d, k)
                                                        for k, _ in self.alphabet)}
            # Only a port with an eligible visible gap can use an anchor.
            limit = len(t[3]) + len(self.need) + 1 + len(opt)
            for n in range(1, limit+1):
                for w in product(self.alphabet, repeat=n):
                    if (V, False) not in w:
                        continue
                    flags = [k for k, flag in w if flag]
                    if len(set(flags)) != len(flags):
                        continue
                    for asleep in powerset(self.need):
                        s = make(met - self.hit[d], asleep, w)
                        if any(subseq(t, u) for u, _ in self.moves(s, [d])):
                            yield s  # optional pre-met requests below
                            for extra in powerset(self.hit[d]):
                                if extra:
                                    yield (s[0] | extra,) + s[1:]

    def decide(self):
        stages = [[self.goal]]
        done = set()
        while not any(subseq(t, self.start) for t in stages[-1]):
            basis = list(stages[-1])
            changed = False
            for t in stages[-1]:
                if t not in done:
                    done.add(t)
                    for pred in self.predecessors(t):
                        if include(basis, pred):
                            changed = True
            if not changed:
                return None
            stages.append(basis)
        s = self.start
        path = []
        for prev in reversed(stages[:-1]):
            s, move = next((u, a) for u, a in self.moves(s) if any(subseq(t, u) for t in prev))
            path.append(move)
        assert subseq(self.goal, s)
        return path


# Direct expansion. Keys are (vertex,port), or V for the top list.
def inspect_graph(solver, labels, lists):
    events, gaps, visited = [], [], set()

    def walk(k):
        visited.add(k)
        for j, v in enumerate(lists[k]):
            gaps.append((k, j))
            event = solver.m if k == V else k[1]
            events.append((v, event))
            for a in solver.cmd[event][labels[v]]:
                walk((v, a))
        gaps.append((k, len(lists[k])))
    walk(V)
    gaps = list(dict.fromkeys(gaps))
    kind = {k: (labels[k[0]], k[1]) if k != V else V for k in lists}
    met = set().union(*(solver.hit[l] for l in labels))
    pending = {k for k in lists if kind[k] in solver.need and not lists[k]}
    asleep = {kind[k] for k in pending-visited}
    flags = set()
    word = []
    for k, _ in gaps:
        mark = k in pending and kind[k] not in flags
        word.append((kind[k], mark))
        if mark:
            flags.add(kind[k])
    return make(met, asleep, word), gaps, events


def append_vertex(solver, labels, lists, d, first):
    s, gaps, _ = inspect_graph(solver, labels, lists)
    items = {key: list(xs) for key, xs in lists.items()}
    new = len(labels)
    # Concrete graph edit. Each key retains its own list and index.
    for i in reversed(range(len(gaps))):
        key, place = gaps[i]
        if key == V:
            enabled = first[solver.m] == i
        else:
            v, a = key
            enabled = (d, a, labels[v]) in solver.links and a in first and i >= first[a]
        if enabled:
            # Use indices in the old list, even when first-visit order
            # interleaves different lists.
            items[key].insert(place, new)
    for v, l in enumerate(labels):
        for a in range(solver.m):
            if not items[v, a] and (l, a) in solver.need and (d, a, l) in solver.links:
                if ((v, a), 0) not in gaps:
                    items[v, a].append(new)
    for a in range(solver.m):
        items[new, a] = []
    labels = labels + (d,)
    u, _, events = inspect_graph(solver, labels, items)
    assert solver.step(s, d, first) == u
    assert list(dict.fromkeys(a for v, a in events if v == new)) == event_order(first)
    return labels, items


def verify_path(solver, path):
    labels, lists = (), {V: []}
    for d, first in path:
        labels, lists = append_vertex(solver, labels, lists, d, first)
    s, _, events = inspect_graph(solver, labels, lists)
    assert subseq(solver.goal, s)
    for v, d in enumerate(labels):
        for chosen, signs, default in solver.tests:
            if d in chosen:
                assert next((signs[a] for i, a in events if i == v and signs[a] in ('+', '-')),
                            default) == '+'
    if len(solver.letters) == 2 and solver.m == 2:
        n = len(labels)-1
        model = (labels[::-1], [tuple(tuple(n-j for j in lists[i, a]) for a in (0, 1))
                                 for i in reversed(range(n+1))], tuple(n-i for i in lists[V]))
        checks = [(sel, solver.cmd[-1], solver.cmd[:-1], signs, res) for sel, signs, res in solver.tests]
        reqs = [set(d for d, hit in enumerate(solver.hit) if j in hit) for j in solver.goal[0]]
        check(model, solver.links, solver.need, reqs, checks)


def cases():
    a, b, z = (0,), (1,), ()
    zero = a, a
    body, prog = (z, a), (zero, (z, z))
    links = [(0, 0, 1), (0, 0, 0)]
    start, end = [(0,)], [(1,)]
    yes = [((0,), ('+', None, ''), '-')]
    pre = [((0,), ('-', None, '+'), '-')]
    post = [((0,), ('+', None, '-'), '-')]
    yield Walk(body, prog, links, [], [], yes), 0
    yield Walk(body, prog, links, [], start, yes), 2
    yield Walk(body, prog, links, [], start, yes+pre), 2
    yield Walk(body, prog, links, [], start, yes+post), 2
    yield Walk(body, prog, links, [], start, pre+post), None
    yield Walk(body, prog, links[1:], [], start, yes), None
    yield Walk(body, prog, links, [(1, 0)], end, yes), 2
    yield Walk(body, prog, [], [(1, 0)], end, yes), None
    # A requirement on a dormant port. The sender cannot be seen there.
    yield Walk(body, prog, [(0, 1, 1)], [(1, 1)], end, []), 2
    yield Walk(body, prog, [], [(1, 1)], end, []), None
    # A growing chain of dependencies is not an accepting finite model.
    yield Walk(body, prog, [(0, 0, 0)], [(0, 0)], start, []), None
    # G must read the earlier port for the three-vertex example to work.
    chain = [(0, 0, 1), (1, 1, 2)]
    yield Walk((z, z, b), ((z, z, z), (z, a, z)), chain, [], start, yes), 3
    yield Walk((z, z, b), ((z, z, z), (z, z, z)), chain, [], start, yes), None


def compare_steps():
    # Compare every step along a small fixed collection of runs with a full
    # expansion. Include repeated port openings and invisible lists.
    resources = [(d, a, l) for d, a, l in product(range(2), repeat=3)]
    solver = Walk(((0, 1), (1,)), (((1,), (0,)), ((1, 0), (0, 1))),
                  resources, [(0, 0), (1, 1), (1, 0)], [(0,), (1,)], [])
    count = 0
    for seed in range(28):
        l, cells = (), {V: []}
        for step in range(5):
            d = (seed//3 + 3*step + seed//(step+1)) % 2
            s, _, _ = inspect_graph(solver, l, cells)
            moves = list(solver.places(d, s[3]))
            for first in moves:
                append_vertex(solver, l, cells, d, first)
                count += 1
            l, cells = append_vertex(solver, l, cells, d, moves[(seed + 11*step) % len(moves)])
    return count


def two_orders():
    for k in range(2, 8):
        n = 2*k
        pi = {1: 2, n: n-1}
        for j in range(1, k):
            pi[2*j], pi[2*j+1] = 2*j+2, 2*j-1
        # Indices 1..n for senders. Receivers n+1..2n. The direct
        # expander indexes labels from 0, so use 0..n-1 in the actual lists.
        orders = []
        for port in (0, 1):
            base = ((), (), (port,))
            progress = [((), (), ()) for _ in range(3)]
            progress[port] = ((2,), (2,), ())
            solver = Walk(base, progress, [], [], [], [])
            labels = (0,) + (1,)*(n-2) + (0,) + (2,)*n
            ls = {(i, a): [] for i in range(2*n) for a in range(3)}
            ls[V] = list(range(n, 2*n)) + list(range(n))
            for i in range(1, n+1):
                ls[n+i-1, 0].append(i-1)
                ls[n+pi[i]-1, 1].append(i-1)
            _, gaps, _ = inspect_graph(solver, labels, ls)
            orders.append([i+1 for (i, p), _ in gaps if p == 2])
        a, b = orders
        assert a == list(range(1, n+1)) and [b.index(i)+1 for i in a] == [pi[i] for i in a]
        adj = {i: {j for j in a if (i-j)*(pi[i]-pi[j]) < 0} for i in a}
        path = [1]
        while path[-1] != n:
            (step,) = adj[path[-1]] - set(path[-2:])
            assert step not in path
            path.append(step)
        assert len(path) == n and len(adj[n]) == 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    good = bad = 0
    for i, (solver, expected) in enumerate(cases()):
        ans = solver.decide()
        assert (None if ans is None else len(ans)) == expected, (i, expected, ans)
        if ans is not None:
            verify_path(solver, ans)
            good += 1
        else:
            bad += 1
        print(i+1, expected, solver.trials)
    two_orders()
    print('PASS:', good, 'models,', bad, 'negative fixed points,', compare_steps(), 'gap updates, 6 paths')
