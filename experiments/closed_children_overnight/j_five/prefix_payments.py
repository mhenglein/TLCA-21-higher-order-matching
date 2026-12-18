"""Small word checks for prefix_payments.md. Python 3.9+, standard library."""
from collections import deque
from itertools import combinations, permutations, product
from functools import lru_cache


def first(word):
    return ''.join(dict.fromkeys(word))


def interleave(a, b):
    for places in combinations(range(len(a) + len(b)), len(a)):
        i, j = iter(a), iter(b)
        yield ''.join(next(i if p in places else j)
                      for p in range(len(a) + len(b)))


def test_union():
    times = 0
    for n in range(1, 4):
        alphabet = 'xyz'[:n]
        words = [''.join(w) for j in range(5)
                 for w in product(alphabet, repeat=j)]
        # Up to a relabelling, prescribed list is alphabet.
        original = [w for w in words if first(w) == alphabet]
        extra = [w for w in words if alphabet.startswith(first(w))]
        for a, b in product(original, extra):
            for w in interleave(a, b):
                assert first(w) == alphabet
                times += 1
    assert first('s' + 'xs') != 'xs'
    print(times, "interleavings, and the failure with just a late slot")


# Single-trigger profiles with marks. Case distinguishes gaps and indices.
# Each profile names the ordered first lists, bit union per index,
# new output words, bits on fresh gaps, and new mark / payer / index.
two = {
    'A': (('k', 'k'), {'k': 128}, ('WGm', 'WGm'), {'W': 1, 'G': 2},
          (('m', 'B', 's'),)),
    'B': (('xs', 'ys'), {'x': 4, 'y': 8, 's': 14}, ('', ''), {}, ()),
    'C': (('r', 'r'), {'r': 1}, ('XHc', ''), {'X': 4, 'H': 16},
          (('c', 'D', 'z'),)),
    'E': (('r', 'r'), {'r': 1}, ('', 'YKd'), {'Y': 8, 'K': 32},
          (('d', 'F', 'z'),)),
    'D': (('z', ''), {'z': 16}, ('', ''), {}, ()),
    'F': (('', 'z'), {'z': 32}, ('', ''), {}, ()),
}

one = {
    'A': (('k',), {'k': 1}, ('WGm',), {'W': 2, 'G': 4}, (('m', 'B', 's'),)),
    'B': (('xs',), {'x': 2, 's': 4}, ('',), {}, ()),
}


def read(at, row):
    return first(''.join(at.get(g, '') for g in row))


def or_bits(at, bits, index):
    cost = 0
    for g, word in at.items():
        if index in word:
            cost |= bits[g]
    return cost


def calculate(table):
    @lru_cache(None)
    def additions(p, q, t, limit):
        # Only the prefixes guaranteed early on track t are needed in the BFS.
        _, _, outputs, bits, _ = table[p]
        needs, allowed, _, _, _ = table[q]
        options = []
        for g in bits:
            eligible = [i for i in allowed if allowed[i] & bits[g] == bits[g]]
            options.append([''.join(w) for n in range(len(eligible) + 1)
                            for w in permutations(eligible, n)])
        early = set()
        for words in product(*options):
            at = dict(zip(bits, words))
            if all(need.startswith(read(at, row))
                   for row, need in zip(outputs, needs)):
                early.add(read(at, outputs[t][:limit]))
        return early

    def path(a, mark, b, s, t, ready):
        start = (a, table[a][2][t].index(mark))
        queue = deque([(start, ())])
        seen = {start}
        while queue:
            (p, limit), via = queue.popleft()
            if any(s in w for w in additions(p, b, t, limit)):
                return via + (b,)
            for c in sorted(ready):
                if not table[c][2][t]:
                    continue
                # Profiles with emissions all have one trigger on this track.
                assert len(table[c][0][t]) == 1
                if not any(additions(p, c, t, limit)):
                    continue
                nxt = (c, len(table[c][2][t]))
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append((nxt, via + (c,)))
        return None

    rank, saved = {}, {}
    for stage in range(1, len(table) + 1):
        ready = set(rank)
        for a in table.keys() - ready:
            tests = {}
            for mark, b, s in table[a][4]:
                if b not in ready:
                    tests[mark] = None
                    break
                for t, row in enumerate(table[a][2]):
                    if mark in row:
                        g = row[row.index(mark) - 1]
                        cost = table[a][3][g]
                        assert table[b][1][s] & cost == cost
                        tests[mark, t] = path(a, mark, b, s, t, ready)
            if all(tests.values()):
                rank[a] = stage
                saved[a] = tests
        if len(ready) == len(rank):
            break
    return rank, saved


def ranks():
    rank, saved = calculate(one)
    assert rank == {'A': 2, 'B': 1} and saved['A']['m', 0] == ('B',)
    rank, saved = calculate(two)
    assert rank == {'B': 1, 'D': 1, 'F': 1, 'C': 2, 'E': 2, 'A': 3}
    assert saved['A'] == {('m', 0): ('C', 'B'), ('m', 1): ('E', 'B')}
    for missing in 'CEDF':
        part = {a: two[a] for a in two if a != missing}
        assert 'A' not in calculate(part)[0]
    print("one-track direct payment, two paths, three ranks and four deletions")


def execute():
    # Keep only one residual per gap. Original selections and insertions
    # use different gaps in the two-track example.
    rows = [['a', 'p', 'h', 'x', 'w'], ['a', 'q', 'i', 'y', 'w']]
    bits = dict(a=128, p=4, q=8, h=16, i=32, x=2, y=2, w=1)
    pending = {}
    count = 0

    def step(name, at, pay=()):
        nonlocal rows, count
        count += 1
        needs, cost, outputs, new, debts = two[name]
        assert set(''.join(at.values())) == set(cost)
        assert all(or_bits(at, bits, i) == cost[i] for i in cost)
        assert tuple(read(at, row) for row in rows) == needs
        tag = str(count)
        for m in pay:
            payer, index, charge = pending.pop(m)
            assert payer == name and cost[index] & charge == charge
            assert all(index in read(at, row[:row.index(m)])
                       for row in rows if m in row)
        bits.update({g+tag: f for g, f in new.items()})
        for m, b, s in debts:
            guard, = {w[w.index(m)-1] for w in outputs if m in w}
            pending[m+tag] = b, s, new[guard]
        for t, row in enumerate(rows):
            out = []
            used = False
            for g in row:
                if g in at and not used:
                    out.extend(z+tag for z in outputs[t])
                    used = True
                if g not in pay:
                    out.append(g)
            rows[t] = out

    base = dict(p='xs', q='ys', x='s', y='s')
    step('B', base)
    step('C', dict(w='r'))
    step('E', dict(w='r'))
    step('D', dict(h='z'))
    step('F', dict(i='z'))
    step('A', dict(a='k'))
    assert 's' not in read(base, rows[0][:rows[0].index('m6')])
    assert 's' not in read(base, rows[1][:rows[1].index('m6')])
    # One path per track, using a common W. The two payers D,F are
    # themselves repeated on the fresh debts from the paths.
    step('C', dict(w='r', W6='r'))
    step('E', dict(w='r', W6='r'))
    step('B', dict(base, X7='xs', Y8='ys'), ('m6',))
    step('D', dict(h='z', H2='z', H7='z'), ('c2', 'c7'))
    step('F', dict(i='z', K3='z', K8='z'), ('d3', 'd8'))
    assert not pending
    print(count, "calls, all five marks paid")


def crossing():
    # Delete a suffix of each input. A protected guard and its mark
    # can appear together or disappear, never one without the other.
    # Then concatenate words, possibly with a repeated contributing list.
    options = [('', 'a', 'aGm', 'aGmb'), ('', 'b', 'bGm', 'bGma'),
               ('', 'u', 'uv')]
    cases = total = 0
    for inputs in product(*options):
        for size in range(1, 5):
            for sources in product(range(len(inputs)), repeat=size):
                word = first(''.join(inputs[i] for i in sources))
                assert ('G' in word) == ('m' in word)
                if 'G' in word:
                    assert 'Gm' in word
                    cases += 1
                for insert in ('', 'xy', 'xyx', 'xyzz'):
                    added = read({'G': insert}, word)
                    assert 'xyz'.startswith(added)
                    if 'm' in word:
                        assert added == read({'G': insert}, word[:word.index('m')])
                total += 1
    print(total, "cuts and joins,", cases, "with the pair still present")


if __name__ == '__main__':
    test_union()
    ranks()
    execute()
    crossing()
