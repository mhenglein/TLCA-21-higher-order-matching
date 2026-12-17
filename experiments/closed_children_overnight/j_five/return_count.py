"""Finite checks for return_count.md. Python 3.9+, standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from opposite_cut import edges, pairs
from rows import PAIRS, at, subset, tables
from tokens import erased

D, H, L, R = range(4)
I = L
PASS = (D, I)
SPLIT = (L, I)
STOP = (D, H)


def menus():
    inside, _ = tables()
    erase = {c: erased(rep) for c, rep in inside.items()}
    old = [v for v in PAIRS if H not in v]
    fresh = [v for v in PAIRS if v.count(H) == 1]
    miss = [c for c in inside if not (c & at(*SPLIT) and c & at(*STOP))]
    counts = Counter()
    for q in old:
        for keep in product((False, True), repeat=len(fresh)):
            req = sum(at(*v) for v, yn in zip(fresh, keep) if yn)
            if any(subset(req | at(*q), c) for c in miss):
                continue
            counts['sufficient'] += 1
            for c in inside:
                if c & at(*q) and subset(req, erase[c]):
                    counts['met'] += 1
                    assert q in [(D, D), PASS, SPLIT]
                    if q == SPLIT:
                        assert req & at(*STOP)
                        counts['split'] += 1
    assert not any(c & at(*PASS) or c & at(D, D) for c in miss)
    return counts


def read(w, seq, live):
    # A positive number is a unary guard, a negative one asks for
    # a particular old binary column, after fixing d_j = x_i.
    for x in w:
        if x < 0:
            if seq[-x-1][0] != L:
                return False
        else:
            u = seq[x-1][1]
            if u != I:
                return u == H
    return live


def forget(seq):
    return tuple((x, D if u == H else u) for x, u in seq)


def direct(k, w):
    # Try the three menu shapes surviving menus(), without using
    # the order of the word until the very last level.
    @lru_cache(None)
    def cost(seq, live):
        if len(seq) == k:
            return int(not live) if read(w, seq, live) else float('inf')
        return min(cost(seq+((D, D),), live),
                   cost(seq+(PASS,), live),
                   cost(seq+(SPLIT,), live) + cost(forget(seq)+(STOP,), False))
    return cost((), True)


def formula(k, w):
    top = len(w)
    first = {x: w.index(x) for x in set(w)}
    counts = {}
    for i in range(1, k+1):
        if -i in first:
            counts[i] = 1 + sum(n for j, n in counts.items()
                                 if first[-i] < first[j])
    # Also verify the canonical proof after replacing all rows of
    # one mark by a single harder row.
    group = {i: [] for i in counts}

    def visit(seq, mark):
        if len(seq) == k:
            assert read(w, seq, not mark)
            if mark:
                group[mark].append(seq)
            return
        i = len(seq)+1
        if first.get(-i, top) < first.get(mark, top):
            visit(seq+(SPLIT,), mark)
            visit(forget(seq)+(STOP,), i)
        else:
            visit(seq+(PASS,), mark)

    visit((), 0)
    for i, traces in group.items():
        assert len(traces) == counts[i]
        meet = tuple(tuple(min(col) for col in zip(*cells)) for cells in zip(*traces))
        assert meet[i-1] == STOP and read(w, meet, False)
    return sum(counts.values())


def compare():
    distribution = Counter()
    for word in permutations((1, 2, 3, -1, -2, -3)):
        ds = edges((word,), 3)
        for selection in product(*ds):
            w = tuple(x if x > 0 else -selection[-x-1] for x in word)
            n = formula(3, w)
            assert n == direct(3, w)
            distribution[n] += 1
    return distribution


def opposite():
    for k in range(1, 9):
        js = tuple(range(1, k+1))
        a, b = pairs(js), pairs(js[::-1])
        assert formula(k, a) == k
        assert formula(k, b) == 2**k-1
        for word in [a, b]:
            prefixed = (1,)+tuple(x if x > 0 else -1 for x in word)
            assert formula(k, prefixed) == 1
        if k <= 5:
            assert direct(k, a) == k
            assert direct(k, b) == 2**k-1
    return k


if __name__ == '__main__':
    print('menus', menus())
    print('by count', compare())
    print('opposite through', opposite())
