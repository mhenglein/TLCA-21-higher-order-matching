"""Minimal positive unequal powers through a given rectangle. Python 3.9+.

frontier(F,G,p,q) returns {(i,j): checked witness} for the minimal
attainable unequal pairs in [1,p] x [1,q], ordered coordinatewise.
It need not return every attainable pair. See positive.md.
"""
from _powers import (a, certify, close_spare, columns, domains, first,
                     global_moves, independent_step, kinds, leaf_a, letter_c,
                     local, miss, power, row)
from replay import lam, normal, order


def tables(fs, gs, p, q, cap):
    operations = {}
    increments = [{}, {}]
    for t, (other, charged, limit) in enumerate(((gs, fs, p), (fs, gs, q))):
        one = certify(other, charged, limit, cap=cap)
        for (n, e), (_, _, r, _, code) in one.items():
            pair = (0, n) if t else (n, 0)
            end = e if t else e[::-1]
            operations[pair, end] = 'probe', pair, r, end, code
            if e == kinds[0]:
                increments[t][n] = code
    return list(operations.values()), increments


def body(code, kids):
    def print_term(env, xs):
        def make(bind, proof, ids):
            return lam(bind, lambda *more: proof(env, tuple((xs+more)[i] for i in ids)))
        return code(env, xs, [make(*kid) for kid in kids])
    return print_term


def thin(ar, group):
    # If x is only a miss or one fixed projection it can be inlined.
    # Otherwise y of the same arity can replace x if y agrees everywhere
    # x is not a miss. A successful word is unchanged by filling misses.
    rs = sorted(set(group))
    cols = list(zip(ar, zip(*(xs for _, _, _, xs in rs))))
    use = []
    for i, (r, vs) in enumerate(cols):
        expect = set(vs)-{miss}
        if not expect or (len(expect) == 1 and next(iter(expect)) in [(j, 0) for j in range(r)]):
            continue
        if any(r == s and (ws != vs or k < i)
               and all(v == miss or v == w for v, w in zip(vs, ws))
               for k, (s, ws) in enumerate(cols)):
            continue
        use.append(i)
    short = {(t, w, leaf, tuple(xs[j] for j in use)) for t, w, leaf, xs in rs}
    return (tuple(ar[j] for j in use), tuple(sorted(short))), tuple(use)


def search(params, starts, limits, probes, costs, cap, stats):
    # Some starting states may be arbitrary cuts in the test harness.
    todo = list(starts)
    yes, moves = {}, {}
    choices = 0
    while todo:
        node = todo.pop()
        if node in moves:
            continue
        ar, rs = node
        if len(moves) >= cap:
            raise RuntimeError('state budget exceeded')
        adj = moves[node] = []
        if len({t for t, *_ in rs}) <= 1:
            exact = first(ar, rs, [], {0})
            if exact is not None:
                yes[node] = exact
            continue

        def add(code, children, compress=False):
            nonlocal choices
            kids = []
            for bind, group in children:
                block = tuple(len(domains(x)) for x in bind)
                if compress:
                    nxt, ids = thin(ar + block, group)
                else:
                    assert not block
                    nxt, ids = (ar, tuple(sorted(set(group)))), tuple(range(len(ar)))
                if nxt == node:
                    return
                kids.append((bind, nxt, ids))
            for _, nxt, _ in kids:
                if nxt not in moves:
                    todo.append(nxt)
            choices += 1
            if choices > cap:
                raise RuntimeError('move budget exceeded')
            adj.append((code, kids))

        for op in [leaf_a, letter_c] + [local(ar, j) for j in range(len(ar))] + probes:
            groups = independent_step(op, rs, costs)
            if groups is not None:
                add(op[4], [((), g) for g in groups])
        # A full literal demand can terminate at a, even when the
        # original endpoint was z. See the restoration proof.
        for i, (t, w, leaf, xs) in enumerate(rs):
            if leaf == 'z' and w == (0,)*limits[t]:
                change = rs[:i] + (row(t, w, 'a', xs),) + rs[i+1:]
                add(lambda env, xs, args: args[0], [((), change)])
        if len(rs) <= 2:
            for code, children in global_moves(params, rs):
                add(code, children, compress=True)

    rounds = 0
    while True:
        rounds += 1
        old = len(yes)
        for node, adj in moves.items():
            if node in yes:
                continue
            for code, kids in adj:
                if all(nxt in yes for _, nxt, _ in kids):
                    yes[node] = body(code, [(bind, yes[nxt], ids) for bind, nxt, ids in kids])
                    break
        if old == len(yes):
            break
    if stats is not None:
        stats.update(states=len(moves), moves=choices, wins=len(yes), rounds=rounds,
                     width=max((len(rs) for ar, rs in moves), default=0),
                     increments=[sorted(d) for d in costs])
    return yes


def frontier(fs, gs, p, q, stats=None, cap=12000):
    """Return a dictionary of minimal pairs. Errors and caps are not decisions."""
    if not __debug__:
        raise RuntimeError('run without -O')
    assert all(isinstance(b, int) and b >= 1 for b in (p, q))
    fs, gs = tuple(fs), tuple(gs)
    ts = tuple(t.ty for t in fs)
    assert ts == tuple(t.ty for t in gs)
    params = []
    for ty, f, g in zip(ts, fs, gs):
        assert order(ty) <= 4
        params.append((columns(ty), tuple(domains(d) for d in domains(ty)),
                       (normal(f)[1], normal(g)[1])))
    probes, costs = tables(fs, gs, p, q, cap)
    start = {(i, j): ((), (row(0, (0,)*i, 'a', ()), row(1, (0,)*j, 'a', ())))
             for i in range(1, p+1) for j in range(1, q+1) if i != j}
    wins = {}
    if stats is not None:
        stats.clear()
    for (i, j), x in start.items():
        if any(u <= i and v <= j for u, v in wins):
            continue
        here = {}
        limited = [op for op in probes if op[1][0] <= i and op[1][1] <= j]
        yes = search(params, [x], (i, j), limited, costs, cap, here)
        if stats is not None:
            stats[i, j] = here
        if x in yes:
            wins[i, j] = yes[x]

    def checked(proof, i, j):
        def debt(t, env, n):
            observed = normal(proof(env, ()))
            return next(costs[t][d] for d in costs[t]
                        if d <= n and observed == normal(power(n-d, a)))
        f, g = debt(0, fs, i), debt(1, gs, j)
        term = close_spare(lam(ts, lambda *env: f(env, (), (g(env, (), (proof(env, ()),)),))))
        assert normal(term(*fs)) == normal(power(i, a))
        assert normal(term(*gs)) == normal(power(j, a))
        return term

    # The iteration order is a linear extension of the product order.
    return {(i, j): checked(proof, i, j) for (i, j), proof in wins.items()}
