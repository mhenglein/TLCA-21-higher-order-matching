"""Checks for one.md. Python 3.9+, standard library and this directory only."""
from collections import Counter
from itertools import permutations, product

from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, check_row, left, read, right

# Unary values act on 0 and 1. B and H are constant. T is identity.
B, H, T = 0, 1, 2
BAD, GOOD, PIN = 'b', 'h', 'p'


def run(word, row, base):
    for letter in reversed(word):
        if row[letter] != T:
            base = row[letter]
    return base


def first(word, row):
    return next((row[i] for i in word if row[i] != T), T)


def endpoint(label, h):
    return {BAD: B, GOOD: h, PIN: H}[label]


def covers(large, small):
    return all(a == b or a == H or b == B for a, b in zip(large, small))


def rule(words, ends):
    """Return case, unary letter indices with their implementations, and new rows."""
    needs = [i for i, e in enumerate(ends) if e == BAD]
    if not needs:
        return 'good', {}, [[(H,)] for _ in words]
    if len(words) == len(needs):
        maps = {w[0]: w for w in words}
        assert len(maps) == len(words)
        return 'bad', maps, [[tuple(H if a == w[0] else B for a in maps)+(B,)]
                             for w in words]
    t, = needs
    s = 1-t
    rows = [None, None]
    for letter in words[t]:
        if letter not in words[s]:
            rows[t], rows[s] = [(H, B)], [(B, H)]
            return 'absent', {letter: words[t]}, rows
    a, c = words[t][0], words[s][0]
    assert a != c
    rows[t], rows[s] = [(H, B, B)], [(B, H, B), (T, T, H)]
    return 'contained', {a: words[t], c: words[s]}, rows


def check_rule(n, words, ends, counts):
    if any(not w and e == BAD for w, e in zip(words, ends)):
        return
    if len(words) == 2 and all(words) and words[0][0] == words[1][0]:
        return  # split or unanimous
    key, maps, rows = rule(words, ends)
    counts[key] += 1
    assert len(maps) <= 2 and sum(map(len, rows)) <= 3
    # Check every row that can possibly occur. Compare evaluation by
    # direct composition from the right with the first-stop calculation.
    for i, w in enumerate(words):
        terminal = ends[i]
        short = tuple(list(maps).index(x) for x in w if x in maps)
        for r in rows[i]:
            assert run(short, r[:-1], endpoint(terminal, r[-1])) == H
        for old in product(range(3), repeat=n):
            if run(w, old, endpoint(terminal, H)) != H:
                continue
            new = tuple(first(v, old) for v in maps.values()) + (H,)
            assert any(covers(new, r) for r in rows[i]), (words, ends, old)
            assert run(short, new[:-1], endpoint(terminal, H)) == H
            counts['old rows'] += 1


def words():
    n = 3
    ws = [w for k in range(n+1) for w in permutations(range(n), k)]
    counts = Counter()
    for k in (1, 2):
        for pair in product(ws, repeat=k):
            for ends in product([BAD, GOOD, PIN], repeat=k):
                check_rule(n, pair, ends, counts)
    # Repetition of an old label, with q unchanged, including a double use
    # of one prefix. Verify all assignments on words of length up to five.
    repeated = 0
    for k in range(6):
        for w in product(range(n), repeat=k):
            for row in product(range(3), repeat=n):
                for end in (B, H):
                    assert run(w, row, end) == run(tuple(dict.fromkeys(w)), row, end)
                    repeated += 1
    print('word check', dict(counts), 'repeat checks', repeated)


def example():
    # t uses xyz, s uses yxz. The selector is applied twice under q
    # and t. The inner call is reached when the outer word passes.
    C = arrow(P, o, o)
    Y = arrow(C, o)
    X = arrow(Y, S, S, S, o, o)
    assert [order(a) for a in (C, Y, X, J.ty)] == [3, 4, 5, 4]

    def answer(y, a, c, last, h):
        return y(lam([P, o], lambda k, z: k(a(c(last(z))), c(a(last(h))))))

    witness = lam([Y, S, S, S, o], answer)
    assert witness.ty == X
    us = [(T, T, T, B)]
    ts = [(H, B, B, B), (T, H, B, B), (T, T, H, B)]
    ss = [(B, H, B, B), (H, T, B, B), (T, T, H, B), (T, T, T, H)]
    short = [[(T, T, B)], [(H, B, B)], [(B, H, B), (T, T, H)]]

    def test(group, data, mode):
        def body(b, g, pin):
            def supply(d):
                if group == 0:
                    return g(lam([o], lambda z: d(left, d(left, z))))
                if group == 1:
                    return d(left, d(left, b))
                return d(right, d(left, b))
            y = lam([C], supply)
            ops = [[K(b), K(pin), I][a] for a in data[:-1]]
            h = [b, pin][data[-1]]
            if mode == 'reduced':
                a, c = ops
                return witness(y, a, c, I, h)
            a, c, last = ops
            if mode == 'old':
                return witness(y, a, c, last, h)
            wt = lam([o], lambda z: a(c(last(z))))
            ws = lam([o], lambda z: c(a(last(z))))
            # A separate inside implementation. It ignores the second
            # parameter of the callback and may fail on q.
            ground = y(lam([P, o], lambda k, z: k(wt(b), ws(h))))
            if mode == 'inside':
                return ground
            assert mode == 'lift'
            return witness(y, wt, ws, I, ground)
        return read(body, int(group != 0))

    good = []
    for i, group in enumerate([us, ts, ss]):
        for row in group:
            for mode in ['old', 'inside', 'lift']:
                trial = test(i, row, mode)
                check_row(trial, mode != 'inside' or i > 0)
                if mode != 'inside':
                    good.append(trial)
        for row in short[i]:
            trial = test(i, row, 'reduced')
            check_row(trial, True)
            good.append(trial)
    for i, row in [(1, (B, H, B)), (2, (T, T, B)), (2, (H, B, B))]:
        check_row(test(i, row, 'reduced'), False)
    # Extra tiny products exercise the target form without large normal forms.
    products = 0
    for i in range(0, len(good), 2):
        assert normal(pack(good[i:i+2])) == normal(J)
        products += 1
    print('typed checks', len(good)+8+3, 'including 3 negative changes, products', products)


def gates():
    total = 0
    # A binary local x projects to j before, and A fits every inside row.
    for j in (0, 1):
        for value in range(4):
            for bit in (0, 1):
                def body(b, g, p):
                    x = [K(K(b)), K(K(p)), left, right][value]
                    slots = [p, p]
                    slots[j] = [b, p][bit]
                    return x(*slots)
                result = [0, 1, bit if j == 0 else 1, bit if j == 1 else 1][value]
                check_row(read(body, 1), result == H)
                total += 1
        def before(b, g, p):
            return g(lam([o], lambda z: (left if j == 0 else right)(
                *([z, b] if j == 0 else [b, z]))))
        check_row(read(before, 0), True)
        total += 1
    print('typed projection checks', total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    words()
    gates()
    example()
