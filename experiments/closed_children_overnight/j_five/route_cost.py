"""Exact cost of common callback lists with a choice of ground exit.

See order-five-j.tex, §39. Python 3.9+ standard library. D is a miss,
A is an answer. An integer r passes through all guards to exit r (zero
based). The cost calculation is separate from the general bounded search.
"""
from functools import lru_cache
from itertools import combinations, product

from bounded_returns import (BEFORE, arrow, b, g, lam, o, order,
                             require, run)
from gate_order import verify
from sharp_returns import cb_type, local, slot_type

MISS, ANSWER = 'D', 'A'


def price(weights, table):
    """Return None or (least cut cost, tree), counting each original index."""
    if any(len(row) != len(weights) for row in table):
        raise ValueError('width mismatch')
    if not all(isinstance(w, int) and w >= 0 for w in weights):
        raise ValueError('use natural numbers')

    @lru_cache(None)
    def rec(group):
        if not group:
            return 0, ()
        best = None
        for j, w in enumerate(weights):
            parts = {}
            for i in group:
                a = table[i][j]
                if a == MISS:
                    break
                if a == ANSWER:
                    continue
                if not isinstance(a,int) or a < 0:
                    raise ValueError('expected D, A, or an exit')
                parts.setdefault(a, []).append(i)
            else:
                if any(len(v) == len(group) for v in parts.values()):
                    continue
                cost = w * len(group)
                children = {}
                for a, next_group in parts.items():
                    child = rec(tuple(next_group))
                    if child is None:
                        break
                    cost += child[0]
                    children[a] = child[1]
                else:
                    if best is None or cost < best[0]:
                        best = cost, (j, children)
        return best

    return rec(tuple(range(len(table))))


def instructions(arities, exits, letter):
    m = len(arities)
    types = [cb_type([s]) for s in arities] + [o]*exits

    def body(*vs):
        def receive(z):
            for c, s in reversed(list(zip(vs[:m], arities))):
                z = c(local(s, z))
            return z
        if letter == MISS:
            return b
        if letter == ANSWER:
            return g(lam([o], receive))
        assert 0 <= letter < exits
        return receive(vs[m+letter])
    return lam(types, body)


def realize(shape, exits, table, plan):
    types = [instructions(s, d, MISS).ty for s, d in zip(shape, exits)]
    rows = [(BEFORE, tuple(instructions(s,d,a) for s, d, a in zip(shape, exits, row))
             + (b,)) for row in table]
    assert order(arrow(*types, o, o)) <= 5
    if plan is not None:
        def body(*vs):
            def build(t):
                if not t:
                    return vs[-1]
                i, arms = t
                cbs = [lam([slot_type(s)], lambda x: x(*([vs[-1]]*s))) for s in shape[i]]
                return vs[i](*cbs, *(build(arms.get(j)) for j in range(exits[i])))
            return build(plan[1])
        witness = lam(types+[o], body)
        verify(witness, rows)
    return types+[o], rows


def maximum(q):
    return 0 if not q else (q*q+3*q-2)//2


def comb(q):
    # Must isolate the first remaining row, then repeat on the rest.
    return [tuple(MISS if t < i else int(t != i) for i in range(q-1))
            +tuple(ANSWER if i == t else MISS for i in range(q)) for t in range(q)]


def thresholds():
    n = 0
    for f, limit in ((1,4), (2,3), (3,3), (4,2)):
        for q in range(1,limit+1):
            shape = [(1,)*f]*(2*q-1)
            exits = [2]*(q-1)+[0]*q
            rows = comb(q)
            plan = price(list(map(len,shape)), rows)
            assert plan[0] == f*maximum(q)
            data = realize(shape, exits, rows, plan)
            result = require(*data, plan[0], pure=True, fuel=1_000_000)
            print('cut q, f, exact, states:', q, f, result.minimum, result.states)
            n += 1
    print('two-sided cut thresholds on the forcing lists:', n)


def array_controls():
    # Every unordered triple of different rows on two operations.
    # Includes dead ends, zero-ary slots, two exits, and shared sources.
    modes = tuple(product([MISS,ANSWER,0,1], repeat=2))
    cases = {}
    for shape in [((1,), (1,)), ((0,), (1,2))]:
        weights = list(map(len,shape))
        counts = {}
        for table in combinations(modes, 3):
            plan = price(weights, table)
            data = realize(shape, [2,2], table, plan)
            budget = max(weights)*maximum(3)
            trial = run(*data, budget, pure=True, fuel=200_000)
            assert trial.status != 'UNKNOWN'
            val = plan and plan[0]
            assert trial.minimum == val, (shape, table, val, trial)
            counts[val] = counts.get(val,0)+1
        cases[shape] = sum(counts.values())
        print('arities and spectrum:', shape, counts)
    print('all triples:', sum(cases.values()))


if __name__ == '__main__':
    thresholds()
    array_controls()
