"""Section 23.3. The largest solvable extension of (B6). Python 3.9+.

One answer is run on every representative, including literal fields
and saved arguments. These tests check exactly the claimed successes
and failures of this answer. The exclusion of every other possible
answer on the failed extensions is a separate argument in the paper.
"""
from collections import Counter

from both_chains import GUARDS, cases, request
from both_five import tree
from both_six import B6, SIX
from bounded_returns import b, order, validate
from lists_prepare import check
from prefix_three import witness


def completion():
    # Blocks i,j,u,k,h,s in order. Each entry gives a block-slot
    # code and zero or two arguments. Missing arguments stand for b.
    t = dict(B6)
    for r in (3, 5, 8):
        for q in (2*r, 2*r+1):
            t[q] = 11
            t[2*q] = t[2*q+1] = 10
    for r in (18, 38, 79):
        t[2*r] = t[2*r+1] = 5
    t[156] = t[157] = 10
    return tree(t, 6)


def exclusion(s, t):
    x, y = s.lstrip('*'), t.lstrip('*')
    if x not in GUARDS and y not in GUARDS:
        return 'no guard'
    if x in ('!l', '!lr', '-', 'l-', 'r-', 'rl-'):
        return 'initial'
    right = ('!r', '!lr', 'r!l')
    dead = ('-', 'l-', 'r-', 'lr-')
    if x == 'l!r' and y in dead+tuple(q for q in GUARDS if q != 'rl!'):
        return 'l!r'
    if x == 'lr!' and y in dead+right:
        return 'lr!'
    if x == 'lr-' and y in right+('rl!',):
        return 'lr-'
    if x in ('l+rl', 'l+rr') and y in right[:2]:
        return 'l+ri'
    if (x.startswith('lr+') or x.startswith('@l')) and y in right:
        return 'long save'
    return 'hit'


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    t = witness(2, 6, completion())
    validate(t, set())
    assert order(t.ty) == 5
    counts = Counter()
    winners = set()
    for pair in cases():
        case = exclusion(*pair)
        check(t(request(*pair), b), 0, case == 'hit')
        counts[case] += 1
        if case == 'hit':
            winners.add(','.join(pair))
    assert sum(counts.values()) == 4177 and counts['no guard'] == 4177-1708
    assert len(winners) == counts['hit'] == 1356
    assert set(SIX) <= winners
    print('all', sum(counts.values()), 'cases', dict(sorted(counts.items())))
    print('includes all seven original requests, with', len(winners)-len(SIX), 'others')


if __name__ == '__main__':
    main()
