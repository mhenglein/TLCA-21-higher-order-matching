"""Section 23.3. Two slots, both arguments, with and without calls under g.

Python 3.9+. Count written calls on a branch. The two lower-bound searches
use open simply typed terms and normalize them, with no interpreter for
restarts or prescribed binder order. The last check separately tests the
four-block construction for the restricted class on all its transcripts.
"""
from functools import lru_cache
from itertools import product

from bounded_returns import G, P, arrow, b, g, lam, o, order, validate
from lists_prepare import check
from prefix_equation import transfer
from prefix_four import ask
from prefix_three import L, R, right_orders, source, witness
from uniform import const

FIVE = '!l,- l!r,- r!,rl- rl!,lr- r-,!l r-,r! rl-,r!l'.split()
FOUR = 'l!,- r!,- lr!,l- lr-,rl! rl!,l- rl-,rl!'.split()
# Node 1 is the root. Its children are 2 and 3. At node p, descend to
# 2*p or 2*p+1. Codes 2*r and 2*r+1 are x and y of zero-based block r.
B5 = {1: 0, 2: 1, 3: 2, 6: 1, 7: 5, 14: 4, 15: 7, 30: 8, 31: 9,
      60: 6, 61: 9, 62: 1, 63: 6}
# Another minimum witness for FIVE. No block 4 on the rightmost path.
SIDE = {1: 0, 2: 1, 3: 6, 6: 4, 7: 3, 12: 1, 14: 2, 15: 5,
        30: 9, 31: 4, 60: 1, 61: 7}
B4 = {1: 0, 2: 1, 3: 2, 6: 5, 7: 3, 12: 7, 13: 4, 24: 1, 25: 4}

# Witnesses with each row in turn deleted. No claim that the list is
# shortest among all lists of this cost.
DROP5 = (
    {1: 0, 2: 2, 3: 3, 4: 3, 5: 3, 6: 2, 7: 5, 14: 6, 15: 7, 28: 4, 29: 7, 30: 1, 31: 4},
    {1: 0, 2: 1, 3: 3, 6: 2, 7: 5, 14: 6, 15: 7, 28: 4, 29: 7, 30: 1, 31: 4},
    {1: 0, 2: 1, 3: 2, 6: 1, 7: 5, 14: 4, 15: 7, 30: 1, 31: 4},
    {1: 0, 2: 1, 3: 4, 6: 2, 7: 7, 12: 1, 14: 6, 15: 3, 30: 5, 31: 2},
    {1: 0, 2: 1, 3: 2, 6: 1, 7: 5, 14: 6, 15: 7, 28: 4, 29: 7, 30: 1, 31: 4},
    {1: 0, 2: 1, 3: 2, 6: 4, 7: 4, 12: 1, 13: 7, 14: 7, 15: 7, 26: 6, 27: 6, 28: 1, 29: 3, 30: 6, 31: 5},
    {1: 0, 2: 1, 3: 2, 6: 1, 7: 5, 14: 4, 15: 7, 30: 1, 31: 6},
)
DROP4 = (
    {1: 0, 2: 3, 3: 1, 4: 1, 5: 5, 10: 4, 11: 4},
    {1: 0, 2: 1, 3: 3, 6: 1, 7: 5, 14: 4, 15: 4},
    {1: 0, 2: 2, 3: 2, 4: 3, 5: 5, 6: 5, 7: 3, 10: 4, 11: 4, 12: 3, 13: 1},
    {1: 0, 2: 2, 3: 2, 4: 1, 5: 5, 6: 5, 7: 3, 10: 4, 11: 4, 12: 3, 13: 1},
    {1: 0, 2: 2, 3: 2, 4: 3, 5: 5, 6: 5, 7: 3, 10: 3, 11: 1, 12: 4, 13: 4},
    {1: 0, 2: 2, 3: 2, 4: 3, 5: 5, 6: 5, 7: 1, 10: 3, 11: 1, 12: 4, 13: 4},
)


@lru_cache(None)
def request(name):
    def supply(c):
        def read(j, word, pin=None):
            if not word:
                assert pin is not None
                return pin
            if word == '-':
                assert pin is None
                return b
            if word.startswith('!'):
                assert pin is None
                return g(lam([o], lambda p: read(j, word[1:], p)))
            d = {'l': L, 'r': R}[word[0]]
            z = const(read(j, word[1:], pin))
            return c(z, d) if j else c(d, z)

        return c(*(const(read(j, w)) for j, w in enumerate(name.split(','))))

    u = lam([arrow(P, P, o)], supply)
    validate(u, {b, g})
    assert order(u.ty) == 4
    return u


def tree(codes, d):
    seen = set()

    def read(p, used):
        if p not in codes:
            return None
        seen.add(p)
        k = codes[p]
        assert 0 <= k < 2*d and k not in used
        new = used | {k}
        return divmod(k, 2), read(2*p, new), read(2*p+1, new)

    value = read(1, set())
    assert seen == codes.keys()
    return value


def positive(d, names, codes, equation=False):
    body = tree(codes, d)
    answer = witness(2, d, body)
    validate(answer, set())
    assert order(answer.ty) == 5
    supplies = [request(s) for s in names]
    for u in supplies:
        check(answer(u, b), 0, True)
    if equation:
        transfer(supplies, answer, d, lam([supplies[0].ty, o], lambda y, z: z))
    return tuple(source(2, d, body, u) for u in supplies)


def reject(d, names):
    """No successful pruned tree. A missing node has a fresh rigid head.

    A hit with a marker still free remains a hit under any filling. A
    permanent miss cannot change. A demanded marker cannot be filled by b.
    Try all pairs not used on its path. No fuel limit or symmetry rule.
    """
    pairs = tuple(product(range(d), range(2)))
    tried = 0

    def search(filled, rows):
        nonlocal tried
        tried += 1
        needed = []
        first = None
        for u in rows:
            result = ask(d, filled, u)
            if result is False:
                return
            if result is not True:
                needed.append(u)
                if first is None:
                    first = result
        if first is None:
            raise AssertionError(('unexpected solution', d, filled))
        used = {filled[first[:i]] for i in range(len(first))}
        for pair in pairs:
            if pair not in used:
                search({**filled, first: pair}, needed)

    search({}, [request(s) for s in names])
    return tried


WORDS = ('', 'l', 'r', 'lr', 'rl')


@lru_cache(None)
def plans(a='', b_=''):
    """A plan is (coordinate, continuation for l, continuation for r).

    A missing continuation means the letter cannot be new. End of word
    always answers at the chosen coordinate, even at the initial query.
    """
    out = []
    for j, v in enumerate((a, b_)):
        def child(d):
            if d in v:
                return (None,)
            return plans(a, b_+d) if j else plans(a+d, b_)
        out.extend((j, l, r) for l, r in product(child('l'), child('r')))
    return tuple(out)


def demand(plan, known):
    """Read ahead in already supplied prefixes only."""
    pos = [0, 0]
    while True:
        j = plan[0]
        if pos[j] == len(known[j]):
            return j
        d = known[j][pos[j]]
        pos[j] += 1
        plan = plan[1+(d == 'r')]
        assert plan is not None


def matrix_tree(plan):
    """Use two ordered pairs. The second block remembers the first turn."""
    start = plan[0]
    codes = {}

    def add(j, p, known, done):
        # Primary block at positions 0 or 2. Probe at 1 or 3.
        slot = 4*int(j != start) + j
        codes[p] = slot
        for i, x in enumerate('lr'):
            q = 2*p+i
            codes[q] = slot+2
            for k, y in enumerate('lr'):
                new = list(known)
                new[j] = y if x == y else y+x
                h = demand(plan, new)
                r = 2*q+k
                if h in done | {j}:
                    codes[r] = 4*int(h != start)+(1-h)
                else:
                    add(h, r, new, done | {j})

    add(start, 1, ['', ''], set())
    return codes


def end(codes, words):
    # Only for plain, nonrepeating words. Check the restart construction
    # separately from the literal tests used for the quantitative bounds.
    state = [None]*4
    p = 1
    seen = set()
    while True:
        key = p, tuple(state)
        assert key not in seen
        seen.add(key)
        i, s = divmod(codes[p], 2)
        j, n = (s, 0) if state[i] is None else state[i]
        if n and s == j:
            p = 2*p+int(words[j][n-1] == 'r')
        elif n == len(words[j]):
            return j
        else:
            state[i] = j, n+1
            for k in range(i+1, 4):
                state[k] = None
            p = 1


def all_matrices():
    distinct = set()
    inputs = tuple(product(WORDS, repeat=2))
    for plan in plans():
        codes = matrix_tree(plan)
        tree(codes, 4)
        matrix = tuple(demand(plan, v) for v in inputs)
        assert matrix == tuple(end(codes, v) for v in inputs)
        distinct.add(matrix)
    assert len(plans()) == len(distinct) == 4232
    print('plain decision tables', len(distinct), 'word pairs per table', len(inputs))
    # Include both start coordinates and every length in literal checks.
    for idx in (0, 1730, 3000, -1):
        plan = plans()[idx]
        names = [','.join(w+('!' if j == demand(plan, v) else '-')
                          for j, w in enumerate(v)) for v in inputs]
        assert all(r is not None for r in positive(4, names, matrix_tree(plan)))
    print('literal rows for four sample tables', 4*len(inputs))


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    for d, names, full, smaller in ((5, FIVE, B5, DROP5), (4, FOUR, B4, DROP4)):
        sources = positive(d, names, full, equation=True)
        assert sources == ((0, 0, 4, 0, 2, 3, 3) if d == 5 else (0, 1, 0, 2, 0, 2))
        print('cost', d, 'zero-based sources', sources)
        assert len(smaller) == len(names)
        for k, codes in enumerate(smaller):
            keep = names[:k]+names[k+1:]
            assert all(r is not None for r in positive(d-1, keep, codes))
        print('single deletions checked at cost', d-1, len(smaller))
        counts = [reject(i, names) for i in range(d)]
        assert counts == ([1, 5, 21, 120, 3263] if d == 5 else [1, 5, 73, 23371])
        print('partial trees rejected from zero through', d-1, counts)
    assert positive(5, FIVE, SIDE) == (0, 0, 3, 0, 1, 2, 2)
    route = right_orders(tree(SIDE, 5), 5)
    assert route == [(0,), (1,), (1, 0), (0,), ()]
    print('rightmost slot orders for the other minimum witness', route)
    all_matrices()


if __name__ == '__main__':
    main()
