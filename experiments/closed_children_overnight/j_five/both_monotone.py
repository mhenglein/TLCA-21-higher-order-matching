"""Two slots with ordered shifts, §23.3 (MC). Python 3.9+ without -O.

Check the finite applications of (F5), the upper certificates and
the three small obstructions. All positive witnesses are tested by
typed normalization on the actual inputs, including saved arguments.
"""
from collections import Counter
from itertools import permutations, product

from both_chains import GUARDS, NAMES, cases, first, gate, request
from both_fixed import candidates
from both_input_probes import ONE, hit, two
from both_oriented import bounded, positive
from both_serial import all_probes, observe
from lists_prepare import lower


def rank(w):
    s = w.lstrip('*')
    if '!' in s:
        return s.index('!')
    return len(s)-1 if s.endswith('-') else 3


def ranks(row):
    return tuple(map(rank, row))


def left(row):
    return all(first(w.lstrip('*')) != 'r' for w in row)


def action(w):
    # At first slot x, test the mate on R only, L only, then both.
    # H hit, D miss, P pass. We give every hole the same continuation.
    s = w.lstrip('*')
    return {'-': 'DDD', '!': 'HHH', '!l': 'DHH', '!r': 'HDH', '!lr': 'DDH',
            'l-': 'PDD', 'l!': 'PHH', 'l!r': 'PDH', 'lr-': 'PPD',
            'lr!': 'PPH'}.get(s, 'PPP')


ROWS = [r for r in cases() if left(r) and any(w.lstrip('*') in GUARDS for w in r)]
ARGS = [request(*r) for r in ROWS]
MOVES = [''.join(map(action, r)) for r in ROWS]
INDEX = dict(zip(ROWS, range(len(ROWS))))
STEPS = range(6)


def bits(test):
    return sum(1 << i for i in range(len(ROWS)) if test(i))


HITS = [bits(lambda i: MOVES[i][j] == 'H') for j in STEPS]
PASSES = [bits(lambda i: MOVES[i][j] == 'P') for j in STEPS]
FULL = (1 << len(ROWS))-1


def tables():
    # Order of the 39 possible readings under inside tests.
    pairs = list(product(ONE[1], repeat=2))
    t = {w: sum(hit(gate(w)(*a), 1) << j for j, a in enumerate(pairs))
         for w in NAMES}
    pairs_checked = 0
    for a, v in product(NAMES, repeat=2):
        if not (t[a] & ~t[v]):
            assert rank(a) <= rank(v)
            if rank(a):
                assert first(a) == first(v)
            pairs_checked += 1
    assert pairs_checked == 385
    print('weak comparisons of readings before identifying equals', pairs_checked)

    # Type-check all six probe columns, with separate names for the holes.
    assert len(ROWS) == 587 == len(INDEX)
    for i, u in enumerate(ARGS):
        for j in STEPS:
            side, arm = divmod(j, 3)
            tree = {'': side}
            if arm != 0:
                tree['0'] = 1-side
            if arm != 1:
                tree['1'] = 1-side
            a = observe(2, u, tree, flat=False)
            assert {'b': 'D', 'a': 'H'}.get(a, 'P') == MOVES[i][j]
    print('typed probes', len(ROWS)*6)


def paths():
    # Move right three times and up three times. Drop (3,3).
    points = {k: bits(lambda i: ranks(ROWS[i]) == k)
              for k in product(range(4), repeat=2)}
    for seq in sorted(set(permutations((0, 0, 0, 1, 1, 1)))):
        v = [0, 0]
        path = []
        for j in seq:
            path.append((tuple(v), points[tuple(v)]))
            v[j] += 1
        yield path


def test_f5():
    grid = list(paths())
    checks = Counter()
    types = Counter()
    lead = bits(lambda i: ranks(ROWS[i])[1] == 0)
    marker = 1 << INDEX['!l', '-']

    def useful(s, steps):
        return any(s & HITS[j] and not (s & ~(HITS[j] | PASSES[j])) for j in steps)

    for name, _, _, allowed in candidates():
        types[name] += 1
        rows = sum(1 << INDEX[r] for r in allowed if left(r))
        for path in grid:
            s = 0
            for point, mask in reversed(path):
                s |= rows & mask
                if s and rows & mask:
                    # At the smallest included rank pair all members
                    # have the same pass status on any one probe.
                    assert useful(s, STEPS), (name, path, point)
                    checks['any'] += 1
                if name == 'Z' and rows & mask & lead:
                    assert useful(s, (3, 4, 5)), (name, path, point)
                    checks['other'] += 1
            if name in ('P', 'U'):
                assert useful(s | marker, (0, 1, 2)), (name, path)
                checks['immediate'] += 1
    assert types == {'U': 160, 'Z': 313, 'P': 1}
    assert checks == {'any': 40290, 'immediate': 3220, 'other': 4695}
    print('case counts', dict(types), 'path tests', dict(checks))


def schedules():
    # 0,1,2 for the first orientation. 3,4,5 for the other.
    def go(t, current, won):
        yield t, won
        for j in STEPS:
            if all(j//3 != a//3 or a < j for a in t):
                yield from go(t+(j,), current & PASSES[j], won | (current & HITS[j]))
    return list(go((), FULL, 0))


def supports(schedules, cap):
    d = {s: t for t, s in schedules if len(t) <= cap}
    result = []
    for s in sorted(d, key=lambda x: -bin(x).count('1')):
        if not any((s & ~old) == 0 for old in result):
            result.append(s)
    assert all(any(not (s & ~big) for big in result) for s in d)
    return [(s, d[s]) for s in result]


def witness_tests():
    # Start with small representatives to keep the search quick.
    # Test the resulting tree on *all* rows in each support.
    values = []
    cb = two(0)+two(1)
    for u in ARGS:
        values.append(sum(hit(u(c), int(i >= 197)) << i for i, c in enumerate(cb)))
    smaller = [sum(1 << i for i, y in enumerate(values) if y != x and not (y & ~x))
               for x in values]
    all_plans = schedules()
    assert len(all_plans) == 245
    for cap, cost in ((4, 3), (6, 4)):
        sets = supports(all_plans, cap)
        checked = 0
        nodes = 0
        for s, t in sets:
            small = [u for j, u in enumerate(ARGS) if s >> j & 1 and not (smaller[j] & s)]
            codes, count = bounded(small, cost)
            assert codes, (t, count)
            group = [u for j, u in enumerate(ARGS) if s >> j & 1]
            positive(group, cost, codes)
            checked += len(group)
            nodes += count
        plans = sum(len(t) <= cap for t, _ in all_plans)
        assert (plans, len(sets), checked) == {4: (165, 28, 10020),
                                              6: (245, 34, 12494)}[cap]
        print('cap, plans, maximal, blocks, typed applications, search nodes',
              cap, plans, len(sets), cost, checked, nodes)


def obstructions():
    example = [('!r', '-'), ('l!', '-'), ('lr-', '!r'),
               ('lr-', 'l!'), ('lr!', 'lr-')]
    args = [ARGS[INDEX[r]] for r in example]
    levels = two(0), two(1)
    data = [{(a, j) for a, xs in enumerate(levels)
             for j, c in enumerate(xs) if hit(lower(u)(c), a)} for u in args]
    assert all(x < y for x, y in zip(data, data[1:]))
    for sub, d in (([args[0], args[2]], 1), (args[:3], 2), (args, 3)):
        codes, count = bounded(sub, d)
        print('rows, rejected length, nodes', len(sub), d, count)
        assert not codes and count == {1: 5, 2: 25, 3: 358}[d]
        answer, _ = bounded(sub, d+1)
        assert answer
        positive(sub, d+1, answer)


def diamond():
    ex = [('!l', '*l-'), ('l!r', '+ll'), ('lr-', 'l!'), ('lr!', '+ll')]
    inputs = [ARGS[INDEX[r]] for r in ex]
    masks = [{i for i, c in enumerate(two(1)) if hit(u(c), 1)} for u in inputs]
    a, d, e, f = masks
    assert a < d < f and a < e < f and d-e and e-d
    positive(inputs, 2, {1: 2, 2: 1, 4: 3, 3: 0, 6: 3})
    for given in (inputs[:3], inputs):
        passing = 0
        for tree in all_probes([0, 1]):
            replies = [observe(2, u, tree, False) for u in given]
            if 'b' not in replies:
                assert 'a' not in replies and len(set(replies)) == 1
                passing += 1
        assert passing == 3
        print('rows, useless passing probes', len(given), passing)


if __name__ == '__main__':
    tables()
    test_f5()
    obstructions()
    diamond()
    witness_tests()
