"""Common terms, separate budgets and the example of §§23.1–23.2."""
from itertools import combinations, product
from math import comb

from basis_budget import add, formula, mask, offers
from basis_cost import costs
from basis_five import LABELS, LONG, P, Q, Y, Z, request, support, term, words
from bounded_returns import b, lam, normal, o
from least_budget import joint, solve
from lists_prepare import replace

THREE = ((0, 'V', 0), (1, 'W', 0), (1, 'W', 1))
E3 = ('y', 0, 'y', 1, 'y', 2, 'z')


def maxima(family):
    """Check downward closure before using the one-bit extension test."""
    bits = [1 << i for i in range(len(LABELS))]
    assert all(k ^ v in family for k in family for v in bits if k & v)
    return {k for k in family if all(k | v not in family for v in bits if not k & v)}


def frontier():
    # Each fixed term gets its best menus separately for each subset.
    best = {}
    for word in (Z, P, E3):
        add(best, offers(word))
    assert best == formula(7) and len(best) == 13184
    assert support(E3) == support(LONG) == support(Q)
    forced = frozenset(k for k in support(Q) if k[0] == 0 and k[1] in 'VWU')
    assert len(forced) == 5
    for budget in range(6):
        admitted = {k for k in best if best[k] <= budget}
        maximal = maxima(admitted)
        predicted = {mask(support(w)) for w in (Z, P)}
        if budget:
            # U alone still needs one further place for an inside W.
            allowed = forced-{(0, 'U', 1)} if budget == 1 else forced
            predicted.update(mask((support(Q)-forced) | set(s))
                             for s in combinations(allowed, budget))
        assert maximal == predicted
        assert len(maximal) == 2+(comb(5, budget) if budget >= 2 else 4*budget)
        print('cap', budget, 'lists', len(admitted), 'maximal', len(maximal))
    first = {}
    for word in (Z, P, LONG):
        add(first, offers(word))
    assert first.keys() == best.keys() and max(first.values()) == max(best.values()) == 5
    assert first[mask(THREE)] == 2 and best[mask(THREE)] == 1
    print('same coverage and worst cost, different minima on',
          sum(best[k] < first[k] for k in best), 'lists')


def cost(word, keys):
    return min(map(max, costs(word, keys)), default=None)


def schedule(word):
    """A separate choice per pair, then one fixed choice per index."""
    pairs = tuple(combinations(THREE, 2))
    flexible = all(cost(word, pair) == 1 for pair in pairs)
    profiles = [costs(word, [k]) for k in THREE]
    fixed = any(all(max(x+y for x, y in zip(a, d)) <= 1
                    for a, d in combinations(triple, 2))
                for triple in product(*profiles))
    # These particular pairs require cost >=1. Unit vectors on a chain
    # can coexist pairwise exactly when they coexist on the triple.
    assert fixed == (cost(word, THREE) == 1)
    assert not fixed or flexible
    return flexible, fixed


def chains():
    first = [None, None]
    count = 0
    for d in range(1, 8):
        for word in words(d, True):
            count += 1
            for i, possible in enumerate(schedule(word)):
                if possible and first[i] is None:
                    first[i] = d
    assert first == [5, 7] and count == 558
    assert schedule(LONG) == (True, False) and schedule(E3) == (True, True)
    print('pair schedules', count, 'chains, first depths', first)


def quote(t):
    return normal(lam([o], lambda x: replace(t, {b: x})))


def check_chain(t, pattern, pure):
    choices = [pattern] if pure else [pattern, pattern[:-1]+('b',)]
    assert quote(t) in [quote(term(x)) for x in choices]


def product_test(pure):
    types = [Y, o]
    rs = [request(j) for j in THREE]
    ps = [(q, 1) for q in combinations(rs, 2)]
    # Use an explicit depth limit for this product. No limit on the
    # separate triple below. The depth limit is not an assumed solution bound.
    assert joint(types, ps, pure, depth=4)[0] is None
    c, t, st = joint(types, ps, pure, depth=5)
    assert c == (1, 1, 1) and st['rank'] == 5 and st['labels'] == 6
    check_chain(t, LONG, pure)
    assert joint(types, [(rs, 1)], pure, depth=6)[0] is None
    v, u, st = solve(types, rs, 1, pure)
    assert v == 1 and st['rank'] == 7 and st['removed'] > 0
    check_chain(u, E3, pure)
    # The lists have a common hit at both V tests. A zero-cost witness
    # for V1 uses z, whereas V0 forces the y head and a pin even at V1.
    a, d = [rs[0]], [request((0, 'V', 1))]
    assert solve(types, a, 1, pure)[0] == 1
    assert solve(types, d, 0, pure)[0] == 0
    assert joint(types, [(a, 1), (d, 0)], pure)[0] is None
    assert joint(types, [(a, 1), (d, 1)], pure)[0] == (1, 1)
    assert solve(types, a+d, 2, pure)[0] == 2
    print('typed joint and single closure OK, pure =', pure)


if __name__ == '__main__':
    frontier()
    chains()
    for mode in (True, False):
        product_test(mode)
