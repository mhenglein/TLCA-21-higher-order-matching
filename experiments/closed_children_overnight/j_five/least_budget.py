"""Small-instance calculation and witness replay for §23.2.

Only the supplied caps are used. This is a bounded check, not an implementation
of the whole decision argument. Assertions and work limits must stay on.
"""
from collections import deque
from functools import lru_cache
from itertools import combinations, product
from typing import NamedTuple

from bounded_returns import arrow, b, domains, g, inhabit, lam, o, order, p, validate
from least_tables import D, DEAD, H, erase, request, tests
from lists_prepare import check, replace

LOCAL = -1


def project(row, keep):
    i, src, xs = row
    return i, src, tuple(xs[j] for j in keep)


def contract(st):
    """Only whole local columns, keeping their first physical names."""
    slots, rows = st
    assert len(rows) == len(set(rows))
    seen = {}
    for j, t in enumerate(slots):
        seen.setdefault((t, tuple(xs[j] for _, _, xs in rows)), j)
    keep = tuple(seen.values())
    smaller = tuple(sorted(project(r, keep) for r in rows))
    assert len(set(smaller)) == len(rows)
    return (tuple(slots[j] for j in keep), smaller), keep


def weights(st, owner, n):
    result = [0]*n
    for i, s, _ in st[1]:
        result[owner[i]] += int(s == LOCAL)
    return tuple(result)


def charge(entry, kids):
    return tuple(max(w, sum(v[j] for v in kids)) for j, w in enumerate(entry))


def fits(need, allowed):
    return all(x <= y for x, y in zip(need, allowed))


@lru_cache(None)
def menus(ty, w, hit, dark, cap):
    args, masks = tests(ty, w)
    quiet = [pr for pr in masks if H not in pr[1]]
    pins = [pr for pr in masks if H in pr[1]]
    out = []
    # More than cap different pins on even one row already exceed the
    # sum at the child cut. Each goes to its own (child, new block).
    for n in range(min(len(pins), cap)+1):
        for ps in combinations(pins, n):
            for q in quiet + ([] if dark else [None]):
                probes = ps if q is None else ps+(q,)
                passing = (1 << len(args))-1
                for pr in probes:
                    passing &= masks[pr]
                # Exclude a vacuous implication. Actual callbacks of a
                # successful move pass the menu, by restoring the source.
                if passing and (passing & ~hit) == 0:
                    out.append(probes)
                assert len(out) < 10000
    # Removing tests preserves a successful derivation by restriction.
    # Use strict literal inclusion only. Keep all incomparable menus.
    return tuple(ps for ps in out if not any(set(q) < set(ps) for q in out))


def choices(types, data, h, row, cap):
    i, src, xs = row
    if h < len(types):
        w, active, erased, shifted = data[i]
        if src == LOCAL:
            w, v = 1, shifted[h]
        else:
            v = active[h] if src == h else erased[h]
        if order(types[h]) >= 3:
            return menus(types[h], w, v, src != h, cap)
    else:
        v = xs[h-len(types)]
    if v == D:
        return ()
    if v == H:
        return ((),)
    return (((v-2, ()),),)


def children(st, ty, selected):
    """Apply the step *before* the next contraction. No sibling union."""
    slots, rows = st
    out = [set() for _ in domains(ty)]
    for r in rows:
        i, s, xs = r
        for j, block in selected[r]:
            if H in block:
                out[j].add((i, LOCAL, erase(xs)+block))
            else:
                out[j].add((i, s, xs+block))
    return tuple((slots+domains(c), tuple(sorted(rs)))
                 for c, rs in zip(domains(ty), out))


class Proof(NamedTuple):
    head: int                    # -1 = spare at an empty node
    selected: dict
    kids: tuple
    rank: int


def close(graph, owner, caps):
    """Synchronous least closure. Each earlier fact has a finite witness."""
    budgets = tuple(product(*(range(k+1) for k in caps)))
    facts = {}
    rank = 0
    while True:
        rank += 1
        new = {}
        for st, moves in graph.items():
            entry = weights(st, owner, len(caps))
            for h, sel, kids in moves:
                # Enumerate literal allocations, also for repeated states.
                available = [tuple(k for k in budgets if (u, k) in facts)
                             for u in kids]
                for split in product(*available):
                    need = charge(entry, split)
                    for k in budgets:
                        if (st, k) in facts or (st, k) in new or not fits(need, k):
                            continue
                        new[st, k] = Proof(h, sel, tuple(zip(kids, split)), rank)
        if not new:
            return facts
        facts.update(new)
        assert rank <= len(budgets)*len(graph)


def source_roots(data):
    """One coordinate per tuple of dark values. No row labels are merged."""
    possible = {}
    for _, active, erased, dark in data:
        live = {j for j, x in enumerate(active) if x != erased[j]}
        if dark in possible:
            possible[dark].intersection_update(live)
        else:
            possible[dark] = live
    for choice in product(*(sorted(js) for js in possible.values())):
        by_dark = dict(zip(possible, choice))
        yield (), tuple((i, by_dark[r[3]], ()) for i, r in enumerate(data))


def check_sources(t, w, args, source):
    """Replay on the actual raw terms with each one coordinate left intact."""
    check(t(*args), w, True)
    if w:
        args = tuple(replace(u, {g: DEAD}) for u in args)
    dark = tuple(replace(u, {g: DEAD, p: b}) for u in args)
    check(t(*dark), w, False)
    for j, u in enumerate(args):
        only = dark[:j]+(u,)+dark[j+1:]
        check(t(*only), w, j == source)


def joint(types, tasks, pure=False, limit=35000, minimize=False, depth=None):
    """For each (list, cap), require this cap on the SAME term.

    Find the least depth. For just one list, minimize=True minimizes its
    cost first. An optional depth limit keeps only answers within it.
    Return (cost tuple, term, observations), or (None,None,...).
    """
    if not __debug__:
        raise RuntimeError("run without -O")
    assert depth is None or depth >= 0
    types = tuple(types)
    tasks = tuple((tuple(trials), k) for trials, k in tasks)
    ty = arrow(*types, o)
    caps = tuple(k for _, k in tasks)
    assert caps and min(caps) >= 0 and order(ty) <= 5
    assert not minimize or len(tasks) == 1
    data, owner = [], []
    for j, (trials, _) in enumerate(tasks):
        labels = dict.fromkeys(request(types, w, ts) for w, ts in trials)
        data.extend(labels)
        owner.extend([j]*len(labels))
    if pure and inhabit(ty) is None:
        return None, None, {}
    roots = list(source_roots(data))
    # Breadth first gives the shallowest occurrence of each state.
    # With a depth limit, expand all rules that could occur there. Filter
    # the resulting root facts by rank as states may be used again later.
    graph, todo = {}, deque((r, 1) for r in roots)

    def wt(u):
        return weights(u, owner, len(caps))

    def options(h, r):
        return choices(types, data, h, r, caps[owner[r[0]]])

    while todo:
        st, d = todo.popleft()
        if st in graph or (depth is not None and d > depth):
            continue
        slots, rows = st
        graph[st] = []
        if not rows and not pure:
            graph[st].append((-1, {}, ()))
            continue
        # Pure empty subgoals use the same head rules, with no row tests.
        assert len(rows) <= len(data)+sum(wt(st)) and fits(wt(st), caps)
        assert all(xs.count(H) == int(s == LOCAL) for _, s, xs in rows)
        for h, a in enumerate(types+slots):
            if d == depth and domains(a):
                continue
            for picked in product(*(options(h, r) for r in rows)):
                limit -= 1
                if limit < 0:
                    raise RuntimeError("small check exceeded its work limit")
                sel = dict(zip(rows, picked))
                cs = children(st, a, sel)
                if fits(charge(wt(st), tuple(map(wt, cs))), caps):
                    kids = tuple(contract(u)[0] for u in cs)
                    graph[st].append((h, sel, kids))
                    todo.extend((t, d+1) for t in kids if t not in graph)

    facts = close(graph, owner, caps)
    stats = dict(labels=len(data), roots=len(roots), states=len(graph), facts=len(facts))
    targets = [(k,) for k in range(caps[0]+1)] if minimize else [caps]
    found = [(u, k) for k in targets for u in roots if (u, k) in facts
             and (depth is None or facts[u, k].rank <= depth)]
    if not found:
        return None, None, stats
    best = min(found, key=lambda key: (key[1], facts[key].rank))
    stats.update(rank=facts[best].rank, nodes=[], removed=0, empty=0)

    def build(raw, key, params, locals_, above):
        # Re-evaluate every menu in the full context, then regenerate the
        # full child matrices. The quotient may change at every child.
        st, keep = contract(raw)
        reduced, k = key
        proof = facts[key]
        assert st == reduced and proof.rank < above
        assert tuple(t.ty for t in locals_) == raw[0]
        assert wt(raw) == wt(st) and fits(wt(raw), k)
        stats['nodes'].append(wt(raw))
        stats['removed'] += len(raw[0])-len(keep)
        stats['empty'] += int(not raw[1])
        if proof.head < 0:
            assert not pure and not raw[1]
            return b, wt(raw), 1

        h = proof.head
        if h >= len(params):
            h = len(params)+keep[h-len(params)]
        head = (params+locals_)[h]
        selections = {}
        for r in raw[1]:
            ps = proof.selected[project(r, keep)]
            assert ps in options(h, r)
            selections[r] = ps
        cs = children(raw, head.ty, selections)
        assert len(cs) == len(proof.kids)
        assert fits(charge(wt(raw), tuple(v for _, v in proof.kids)), k)
        args, costs, depths = [], [], []
        for child, u, child_key in zip(domains(head.ty), cs, proof.kids):
            def body(*block):
                v, cost, d = build(u, child_key, params, locals_+block, proof.rank)
                costs.append(cost)
                depths.append(d)
                return v
            args.append(lam(domains(child), body))
        cost = charge(wt(raw), costs)
        assert fits(cost, k)
        return head(*args), cost, 1+max(depths, default=0)

    def start(*params):
        v, cost, depth = build(best[0], best, params, (), len(facts)+1)
        assert depth == stats['rank'] and (not minimize or cost == best[1])
        stats['cost'] = cost
        return v
    term = lam(types, start)
    validate(term, set() if pure else {b})
    assert term.ty == ty
    by_dark = {}
    stats['sources'] = tuple(s for _, s, _ in best[0][1])
    for i, s, _ in best[0][1]:
        assert by_dark.setdefault(data[i][3], s) == s
    for trials, _ in tasks:
        for w, args in trials:
            dark = request(types, w, args)[3]
            check_sources(term, w, args, by_dark[dark])
    return stats['cost'], term, stats


def solve(types, trials, cap, pure=False):
    costs, term, stats = joint(types, [(trials, cap)], pure, minimize=True)
    return costs[0] if costs else None, term, stats
