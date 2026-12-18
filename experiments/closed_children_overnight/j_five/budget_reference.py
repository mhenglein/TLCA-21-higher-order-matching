"""Small direct reading of §3 for comparison with bounded_returns.py.

Share the typed input and callback tables. Enumerate the literal subsets of
probes, including redundant ones. Keep exact columns and exact rows. No
normalization of direction numbers, collision checks, bypass, barrier or
optimistic frontier. This is a control on the search, not a separate proof.
"""
from itertools import combinations, product

from bounded_returns import (
    BEFORE, INSIDE, D, H, LOCAL, P, S, G, I, K, Search, arrow, b, domains, fst,
    g, lam, o, order, p, run, snd)


def step_choices(engine, head, i, src, xs, cache):
    if head >= len(engine.types):
        value = xs[head-len(engine.types)]
    else:
        w, data = engine.requests[i]
        if src == LOCAL:
            w, value = INSIDE, data.shifted[head]
        elif head == src:
            value = data.active[head]
        else:
            value = data.erased[head]
        ty = engine.types[head]
        if order(ty) >= 3:
            key = ty, w, value, src == head
            if key not in cache:
                points, _, _, fails, _ = engine.tests(ty, w)
                yes = []
                for use in range(1 << len(points)):
                    probes = tuple(t for j,t in enumerate(points) if use & (1 << j))
                    quiet = sum(H not in ys for _,ys in probes)
                    if quiet > 1 or (src != head and quiet != 1):
                        continue
                    if all(use & mask or value & (1 << j) for j,mask in enumerate(fails)):
                        yes.append(probes)
                cache[key] = yes
            return cache[key]
    if value == H:
        return [()]
    if value == D:
        return []
    return [((value-2, ()),)]


def state(columns, tasks):
    rows = sorted(set(tasks))
    seen = {}
    for j,t in enumerate(columns):
        seen.setdefault((t, tuple(xs[j] for _,_,xs in rows)), j)
    idx = tuple(seen[key] for key in sorted(seen, key=lambda k: (len(domains(k[0])), k[1])))
    return (tuple(columns[j] for j in idx),
            tuple((i,s,tuple(xs[j] for j in idx)) for i,s,xs in rows))


def count(st):
    return sum(s == LOCAL for _,s,_ in st[1])


def raw(types, trials, k, limit=40_000):
    engine = Search(2_000_000)
    engine.types = tuple(types)
    engine.requests = tuple(dict.fromkeys(engine.input(*r) for r in trials))
    roots = []
    options = [[j for j in range(len(types)) if v.active[j] != v.erased[j]]
               for _,v in engine.requests]
    for choice in product(*options):
        roots.append(state((), [(i,s,()) for i,s in enumerate(choice)]))
    graph, cache = {}, {}
    todo = list(roots)
    while todo:
        st = todo.pop()
        if st in graph:
            continue
        columns, tasks = st
        graph[st] = set()
        if not tasks:
            graph[st].add(())
            continue
        for h,t in enumerate(engine.types + columns):
            menus = [step_choices(engine, h, *row, cache) for row in tasks]
            for selections in product(*menus):
                limit -= 1
                if limit < 0:
                    return 'UNKNOWN', len(graph)
                children = [[] for _ in domains(t)]
                for (i,s,xs), tests in zip(tasks, selections):
                    for j,v in tests:
                        if H not in v:
                            children[j].append((i,s,xs+v))
                        else:
                            erased = tuple(D if u == H else u for u in xs)
                            children[j].append((i,LOCAL,erased+v))
                kids = tuple(state(columns+domains(c), ts) for c,ts in zip(domains(t), children))
                if sum(map(count, kids)) <= k:
                    graph[st].add(kids)
                    todo.extend(child for child in kids if child not in graph)
    # Each layer is one greater proof depth. No cyclic supporting evidence.
    costs = {}
    while True:
        nxt = dict(costs)
        for st, alternatives in graph.items():
            for kids in alternatives:
                if all(x in costs for x in kids):
                    cost = max(count(st), sum(costs[x] for x in kids))
                    if cost <= k:
                        nxt[st] = min(cost, nxt.get(st, k+1))
        if costs == nxt:
            return min((costs[x] for x in roots if x in costs), default=None), len(graph)
        costs = nxt


def checks():
    from listed_weights import records, request
    for arity in (1,2):
        ts = [request((arity,), item) for item in records(1)]
        y = ts[0][1][0].ty
        for row in ts:
            yield [y], (row,), 1
            if arity == 1:
                yield [y], (row,), 2
        if arity == 1:
            for pair in combinations(ts, 2):
                yield [y], pair, 0
                yield [y], pair, 1

    ts = [(BEFORE, (g,)), (INSIDE, (lam([S], lambda u: u(p)),)),
          (BEFORE, (lam([S], lambda u: u(g(I))),)),
          (BEFORE, (lam([S], lambda u: u(b)),)), (INSIDE, (lam([S], lambda u: p),))]
    for a, c in combinations(ts, 2):
        yield [G], (a, c), 2
        yield [P, G], ((a[0], (fst,)+a[1]), (c[0], (snd,)+c[1])), 2

    for x, y in product((b, g(I)), (b, p)):
        yield [o,o], [(BEFORE, (x, g(I))), (INSIDE, (p,y))], 0


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    n = total = empty = 0
    for types, rows, cap in checks():
        value, size = raw(types, rows, cap)
        assert value != 'UNKNOWN'
        answer = run(types, rows, cap)
        assert answer.status != 'UNKNOWN' and answer.minimum == value
        n += 1
        empty += int(value is None)
        total += size
    print('PASS:', n, 'comparisons including', empty, 'empty at cap,', total, 'reference states')


if __name__ == '__main__':
    main()
