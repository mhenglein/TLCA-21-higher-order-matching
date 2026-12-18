"""Sharp cut cost for a chain of literal calls at J. See §38.

Run with python3 -B, using bounded_returns.py and gate_order.py in this
directory. These are small controls, not a checker for the general proof.
"""
from itertools import permutations, product

from bounded_returns import (
    BEFORE, INSIDE, D, H, K, S, Search, arrow, b, g, lam, o, order, require, run)
from gate_order import search, verify


def supplies(m):
    c = arrow(S, o)
    args = [c]*m + [o]

    def fold(cs, end):
        for cb in reversed(cs):
            end = cb(K(end))
        return end

    owner = lam(args, lambda *vs: g(lam([o], lambda v: fold(vs[:-1], v))))
    through = lam(args, lambda *vs: fold(vs[:-1], vs[-1]))
    dead = lam(args, lambda *vs: b)
    return owner, through, dead


def instance(q, m, switches=None):
    owner, through, dead = supplies(m)
    if switches is None:
        switches = {(i,t): i < t for i in range(q) for t in range(q) if i != t}
    rows = []
    for t in range(q):
        vs = tuple(owner if i == t else through if switches[i,t] else dead
                   for i in range(q))
        rows.append((BEFORE, vs+(b,)))
    return (owner.ty,)*q+(o,), rows


def menus():
    n = 0
    for m in range(1,6):
        a, y, _ = supplies(m)
        engine = Search(2_000_000)
        for f, level, dark in [(a,BEFORE,False), (y,BEFORE,True), (y,INSIDE,True)]:
            value = engine.observe(f.ty, f, level, not dark)
            choices = engine.menus(f.ty, level, value, dark)
            hits = tuple((j, (H,)) for j in range(m))
            wanted = {hits}
            if dark:
                wanted = {hits[:j]+((j,(D,)),) for j in range(m)}
                wanted.add(hits+((m,()),))
            assert set(choices) == wanted
            n += len(choices)
    print('met minimal menus at owner and both passing levels, m=1..5:', n)


def cases():
    total = 0
    rows_checked = 0
    for m in range(1, 4):
        for q in range(1, 7):
            types, rows = instance(q,m)
            assert order(arrow(*types, o)) == 5
            verdict = search(types, rows, pure=True, fuel=2_000_000)
            assert verdict.status == 'CHAIN', verdict.status
            assert [i for _, i, _ in verdict.order] == list(range(q))
            assert verdict.candidates == tuple({j} for j in range(q))
            rows_checked += verify(verdict.witness, rows)
            total += 1
            cost = m*q*(q+1)//2
            for node, peak in ((True, q), (False, cost)):
                result = require(types, rows, peak, pure=True, node_only=node,
                                 fuel=1_000_000)
                assert result.minimum == peak
            if q == 6:
                print('q, f, peak at node, across cut:', q, m, q, cost)
    print('pairs of exact thresholds, typed rows, packed products:',
          total, rows_checked, total)


def orders():
    # All choices of supplying the transmitting function or a miss on
    # the six off-diagonal entries. A miss requires t to precede i.
    q = 3
    pairs = [(i,t) for i in range(q) for t in range(q) if i != t]
    counts = {}
    for bits in product((False, True), repeat=len(pairs)):
        switches = dict(zip(pairs, bits))
        types, rows = instance(q, 1, switches)
        paths = [perm for perm in permutations(range(q))
                 if all(passable or perm.index(t) < perm.index(i)
                        for (i,t), passable in switches.items())]
        r = search(types, rows, pure=True)
        assert r.status == ('CHAIN' if paths else 'IMPOSSIBLE'), (bits, r)
        if paths:
            assert tuple(i for _, i, _ in r.order) in paths
        cap = q*(q+1)//2
        trial = run(types, rows, cap, pure=True)
        assert trial.status == ('FOUND' if paths else 'EMPTY_AT_CAP')
        counts[trial.minimum] = counts.get(trial.minimum, 0)+1
    print('3-by-3 supply arrays by least cost, None for no order:', counts)


def direct():
    from budget_reference import raw
    # Extra controls on the threshold. No column folding or barrier tests.
    for q, m in ((1,1), (1,2), (2,1)):
        types, rows = instance(q, m)
        cost = m*q*(q+1)//2
        assert raw(types, rows, cost-1)[0] is None
        assert raw(types, rows, cost)[0] == cost
    print('direct rule checks at both thresholds: 3 lists')


if __name__ == '__main__':
    menus()
    cases()
    orders()
    direct()
