"""Three maximal extensions of six requests in Section 23.3.

Use both_chains for all typed representatives. The lower bounds
and the completeness of the three cases are proved in the paper.
Python 3.9+. No enumerated bound on arbitrary solutions is assumed.
"""
from collections import Counter
from itertools import combinations

from both_chains import GUARDS, cases, request
from both_directions import kind
from both_extension import completion
from both_five import tree
from bounded_returns import b, lam, o, order, validate
from lists_prepare import check
from prefix_equation import cost, transfer
from prefix_three import witness

BASE = '!r,- r!l,- l!,- lr-,!l lr-,l!r lr-,r!'.split()
K5 = 'l!,- l!r,r+rl lr-,!l lr-,l!r lr-,r! lr!,rl- lr+rr,r!l'.split()
K6 = BASE[:2]+K5
FIVE = {1: 0, 2: 1, 3: 3, 6: 2, 7: 5, 14: 2, 15: 7,
        30: 8, 31: 6, 60: 9, 61: 9, 62: 1, 123: 6}
SIX = {1: 8, 2: 10, 3: 9, 4: 0, 5: 9, 6: 6, 7: 6, 8: 1, 9: 3,
       18: 2, 19: 5, 38: 2, 39: 7, 78: 9, 79: 6, 156: 6,
       157: 6, 158: 1, 159: 1}


# One four-block tree for each single deletion of K5 in row order.
DELETIONS = (
    {1: 0, 2: 2, 3: 2, 4: 5, 6: 5, 8: 4, 9: 7, 12: 6, 13: 4, 18: 4, 19: 1, 24: 7, 25: 7, 26: 1, 51: 4},
    {1: 0, 2: 1, 3: 2, 6: 5, 7: 5, 12: 4, 13: 7, 14: 6, 15: 4, 26: 4, 27: 3, 28: 7, 29: 7, 59: 4},
    {1: 0, 2: 1, 3: 3, 6: 4, 7: 2, 12: 5, 13: 7, 14: 1, 26: 2, 27: 5, 55: 2},
    {1: 0, 2: 1, 3: 3, 6: 2, 7: 5, 14: 6, 15: 4, 28: 7, 29: 7, 30: 1, 59: 4},
    {1: 0, 2: 1, 3: 2, 6: 5, 12: 4, 13: 7, 26: 4, 27: 1, 55: 4},
    {1: 0, 2: 1, 3: 2, 6: 4, 12: 7, 24: 6, 25: 6, 50: 1},
    {1: 0, 2: 1, 3: 3, 6: 2, 7: 4, 14: 7, 15: 7, 28: 5, 29: 6, 30: 2, 31: 1, 58: 1},
)


def outcome(x, z):
    """The six exceptional sets, the common part, and the exclusions."""
    x, z = x.lstrip('*'), z.lstrip('*')
    if x not in GUARDS and z not in GUARDS:
        return 'no guard'
    if x in ('!l', '!lr', '-', 'l-', 'r-', 'rl-'):
        return 'initial'
    if x in ('l!r', 'lr!') and z in ('-', 'l-', 'r-', 'lr-'):
        return 'short'
    if x == 'l!r' and z in GUARDS and z != 'rl!':
        return 'guard'
    if x in ('l!', '!', 'r!', '!r', 'r!l', 'rl!') or x.startswith('r'):
        return 'common'
    if x[0] in '+@' and x[1] == 'r':
        return 'common'
    a = kind(x)
    if a in 'dept' and z in ('!r', '!lr'):
        return 'N'
    if z[0] == 'r' or z[0] in '+@' and z[1] == 'r':
        k = kind(z)
        if a == 'c' and k in 'de':
            return 'A'
        if a == 'e' and k == 'd':
            return 'F'
        if a == 'd' and k in 'ce' or a == 'e' and k == 'c':
            return 'B'
        if a == 't' and k == 'c':
            return 'T'
        if a == 'c' and k in 'pt':
            return 'P'
    return 'common'


def complete():
    def w(table, q, block):
        table[q] = 2*block+1
        table[2*q] = table[2*q+1] = 2*block

    four = {1: 0, 2: 2, 3: 1, 4: 4, 5: 1, 8: 5, 9: 7, 18: 6, 19: 6}
    for r in (6, 7, 10, 11, 16, 17):
        w(four, r, 3)
    for r in (36, 37, 38, 39):
        four[r] = 5
    six = dict(SIX)
    for r in (36, 37, 76, 77):
        six[r] = 1
    for r in (13, 15, 10, 11, 16, 17):
        w(six, r, 1 if r in (13, 15) else 3)
    return (witness(2, 4, tree(four, 4)), witness(2, 6, completion()),
            witness(2, 6, tree(six, 6)))


def tables():
    answers = complete()
    assert [cost(t) for t in answers] == [4, 6, 6]
    for t in answers:
        validate(t, set())
        assert order(t.ty) == 5
    bins = Counter()
    win = [set(), set(), set()]
    for pair in cases():
        key = outcome(*pair)
        bins[key] += 1
        u = request(*pair)
        for i, codes in enumerate(('NBTP', 'AFP', 'FT')):
            yes = key == 'common' or key in codes
            check(answers[i](u, b), 0, yes)
            if yes:
                win[i].add(','.join(pair))
    assert sum(bins.values()) == 4177
    assert [len(v) for v in win] == [1414, 1356, 1344]
    assert len(set.intersection(*win)) == 1323
    assert len(set.union(*win)) == 1423
    assert set(BASE) <= set.intersection(*win)
    assert set(K6) <= win[2]
    assert all(a-b and b-a for a, b in combinations(win, 2))
    print('representatives', dict(sorted(bins.items())))
    print('three maximal sets', [len(s) for s in win], 'typed tests', 3*sum(bins.values()))


def examples():
    assert len(DELETIONS) == len(K5)
    for omit, code in enumerate(DELETIONS):
        term = witness(2, 4, tree(code, 4))
        validate(term, set())
        assert order(term.ty) == 5 and cost(term) == 4
        for j, s in enumerate(K5):
            check(term(request(*s.split(',')), b), 0, j != omit)
    print('four-block deletion tests', len(K5)*len(DELETIONS))

    for rows, d, t in ((K5, 5, FIVE), (K6, 6, SIX)):
        term = witness(2, d, tree(t, d))
        inputs = [request(*s.split(',')) for s in rows]
        for u in inputs:
            check(term(u, b), 0, True)
        transfer(inputs, term, d, lam([inputs[0].ty, o], lambda _y, z: z))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    examples()
    tables()
