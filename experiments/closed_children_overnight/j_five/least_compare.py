"""Two independent comparisons for the check of §23.2. Python 3.9+.

Both calculations use the project term type and observers. Compare
callback generation first, then joint least depths against fixed syntax.
"""
from collections import Counter
from itertools import combinations, product

from basis_five import LABELS, Y, request, words
from bounded_returns import P, S, Search, arrow, o
from least_basis import cost
from least_budget import joint
from least_tables import grid, profiles


def tables():
    engine = Search(100000)
    types = {arrow(*args, o) for n in range(3)
             for args in product((o, S, P), repeat=n)}
    types.update([arrow(P, P), arrow(S, S, P), arrow(P, S, o, o)])
    total = 0
    for t, w in product(sorted(types, key=str), (0, 1)):
        pts = grid(t)
        got = {tuple(frozenset(x for j, x in enumerate(pts) if mask & (1 << j))
                     for mask in key) for key, _, _ in profiles(t, w)}
        assert got == set(engine.callback(t, w)), (t, w)
        total += len(got)
    assert (2*len(types), total) == (32, 771)
    print('callback tables', 2*len(types), 'profiles', total)


def pairs():
    """Try every pair of distinct singleton lists at both low budgets.

    For a fixed chain the two menu choices are independent. Compare the
    first successful depth through three. None means no such short chain.
    """
    hist = Counter()
    for pure in (True, False):
        table = [(d, {i: cost(t, [i]) for i in LABELS})
                 for d in (1, 2, 3) for t in words(d, not pure)]
        for a, h in combinations(LABELS, 2):
            for k, l in product((0, 1), repeat=2):
                expect = next((d for d, v in table if v[a] is not None and v[a] <= k
                               and v[h] is not None and v[h] <= l), None)
                tasks = [([request(a)], k), ([request(h)], l)]
                _, _, info = joint([Y, o], tasks, pure, depth=3)
                assert expect == info.get('rank'), (a, h, k, l, pure)
                hist[expect] += 1
    assert hist == {None: 1418, 1: 528, 2: 152, 3: 110}
    print('joint depths through three', sum(hist.values()), 'cases', hist)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    tables()
    pairs()
