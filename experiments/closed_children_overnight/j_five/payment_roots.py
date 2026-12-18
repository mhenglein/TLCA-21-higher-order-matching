"""Finite comparison controls for payment_roots.md, Python 3.9+."""
from itertools import permutations, product
from random import Random


def controlling():
    # 0 is an absent reading. A smaller positive number is earlier.
    samples = 0
    r = Random(211218)
    for _ in range(3000):
        words, marks = r.randrange(1, 8), r.randrange(1, 10)
        owner = [r.randrange(words+1) for _ in range(marks)]
        data = [[r.randrange(1, 100) if x == i+1 else 0 for i in range(words)]
                for x in owner]
        leaders = set()
        for t in range(words):
            active = [j for j, row in enumerate(data) if row[t]]
            if active:
                leaders.add(min(active, key=lambda j: data[j][t]))
        if not leaders:
            leaders.add(0)
        pairs = []
        for row in data:
            def earlier(w):
                return all(not q or 0 < p <= q for p, q in zip(w, row))
            pairs.append((data[next(j for j in leaders if earlier(data[j]))], row))
        assert len(leaders) <= words
        # A simultaneous prefix cut per old list, and joins of whole lists.
        bounds = [r.randrange(101) for _ in range(words)]
        uses = [r.choices(range(words), k=r.randrange(8))
                for _ in range(r.randrange(1, 7))]

        def mapped(w):
            def at(seq):
                for i, t in enumerate(seq):
                    if 0 < w[t] <= bounds[t]:
                        return 100*i + w[t]
                return 0
            return [at(seq) for seq in uses]

        for a, b in pairs:
            x, y = mapped(a), mapped(b)
            assert all(not q or 0 < p <= q for p, q in zip(x, y))
            samples += 1
    print(samples, "controller comparisons past cuts and joins")


def least_closure(n):
    # Full comparisons for the two tables of payment_cycles.md.
    # Here Xi, Yj and the guards are actual separate input lines,
    # each with an unlimited supply of adjacent pieces.
    # t order X1 G0 X2 G1 Y1 ... Xn G(n-1) Y(n-1)
    x = lambda i: 3*i
    g = lambda j: 3*j+4
    y = lambda j: 3*j+5

    # One placement per index. For the given layout the physical orders
    # of X and of Y agree between readers, so these describe all possible
    # first lines. u requires first Y_j before X_i, hence j <= i.
    payers = []
    for d in range(n):
        if x(n) < g(d):
            payers.append(('B', d, n, None))
        for i in range(1, n):
            for j in range(1, i+1):
                if x(i) < g(d) < y(j):
                    payers.append(('A', d, i, j))

    good = {}
    stage = 0
    while True:
        stage += 1
        first_guard = min((g(q[1]) for q in good), default=10**9)
        more = {q: stage for q in payers if q not in good
                and (q[0] == 'B' or first_guard < y(q[3]))}
        if not more:
            break
        good.update(more)
    # Root has to pay Z at the start, so it must have x in the G0 line.
    result = min(rank for q, rank in good.items() if q[1] == 0)
    return result, len(payers)


def forward():
    # A gap can occur twice and several gaps can carry the same index.
    # In a physical display a prefix ends at a cut among these occurrences.
    # Test on the first *point* supplying the trigger on this word.
    cases = pass_count = fail = 0
    for seq in product('abcd', repeat=5):
        for cut in range(6):
            prefix = set(seq[:cut])
            for values in product('xy', repeat=4):
                slot = dict(zip('abcd', values))
                if 'x' not in map(slot.get, seq):
                    continue
                trigger = next(g for g in seq if slot[g] == 'x')
                stored_test = trigger not in prefix
                # Replace each x placement by a mark, then erase all x
                # repetitions after the first. Leave y placements alone.
                actual = ['m' if slot[g] == 'x' else g for g in seq]
                before = set(actual[:actual.index('m')])
                assert stored_test == (prefix <= before)
                cases += 1
                pass_count += stored_test
                fail += (not stored_test and
                         any(g not in prefix and slot[g] == 'x'
                             for g in seq[cut:]))
    print(cases, "forwarding tests,", pass_count, "possible,",
          fail, "false positives from just a later point")


def incomparable():
    t = ['m'+str(i) for i in range(1, 6)]
    u = list(reversed(t))
    for a, b in permutations(t, 2):
        assert (t.index(a) < t.index(b)) != (u.index(a) < u.index(b))
    print("5 incomparable marks on two ordered readers")


if __name__ == '__main__':
    controlling()
    counts = [least_closure(i) for i in range(2, 66)]
    assert [k for k, _ in counts] == list(range(2, 66))
    print("64 closures,", sum(size for _, size in counts), "selection descriptions")
    forward()
    incomparable()
