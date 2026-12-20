"""Additional comparisons for §23.2. Python 3.9+.

Share the project term type and observers. Compare callback generation,
empty syntax, source assignments and joint depths against fixed syntax.
"""
from collections import Counter
from itertools import combinations, product

from basis_five import LABELS, Y, request, words
from bounded_returns import (I, P, S, Search, arrow, b, domains, fst, g, normal,
                             o, order, p, snd)
from least_basis import cost
from least_budget import joint, solve
from least_tables import grid, profiles
from lists_prepare import closure, shapes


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


def empty():
    """Test both conventions on all types through six arrows and order five."""
    def depth(e):
        return 1+max((depth(x) for x in e[1]), default=0)

    seen = Counter()
    for size in range(7):
        for ty in shapes(size):
            if order(ty) > 5:
                continue
            for pure in (True, False):
                n, t, info = solve(domains(ty), [], 0, pure)
                assert (t is not None) == (not pure or closure(ty))
                if t and pure:
                    assert n == 0 and depth(normal(t)[1]) == info['rank']
                if not pure:
                    assert n == 0 and info['rank'] == 1
                seen[pure, info.get('rank')] += 1
    assert seen == {(False, 1): 186, (True, 1): 110, (True, None): 55, (True, 2): 21}
    print('empty lists by pure flag and depth', seen)


def coordinates(pure):
    """The same successful syntax determines a unique surviving coordinate."""
    hit = g(I)
    both, inside = (0, (hit, hit)), (1, (p, p))
    left, right = (1, (p, b)), (0, (b, hit))

    def compare(a, d):
        return joint([o, o], [(a, 0), (d, 0)], pure)

    # Two choices, each shared by the two components.
    c, _, info = compare([both], [both])
    assert c == (0, 0) and info['roots'] == 2 and info['labels'] == 2
    assert len(set(info['sources'])) == 1
    # Fixed coordinate for all four labels, including different levels.
    c, t, info = compare([both], [both, inside, right])
    assert c == (0, 0) and info['roots'] == 1 and info['sources'] == (1,)*4
    assert normal(t) == normal(snd)
    assert compare([both, left], [inside])[2]['sources'] == (0,)*3
    # Individual hits do not make a common body.
    c, _, info = compare([both, left], [both, right])
    assert c is None and info['roots'] == 0

    # Different dark selectors can route one syntax to different sources.
    rs = [([(0, (fst, hit, b))], 0), ([(1, (snd, b, p))], 0)]
    c, _, info = joint([P, o, o], rs, pure)
    assert c == (0, 0) and info['sources'] == (1, 2)
    print('source agreement and distinct selectors OK, pure =', pure)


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
    empty()
    for mode in (True, False):
        coordinates(mode)
    pairs()
