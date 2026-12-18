"""Literal calls in series at J. See order-five-j.tex, §38.

Small prepared lists only. Input terms and levels follow bounded_returns.py.
NO_ORDER excludes a solution with separate written sources for the different
before erasures under the hypotheses in the paper. It allows shared sources.
A work limit is a separate outcome. Python 3.9+, standard library.
"""
from itertools import combinations, permutations, product
from typing import NamedTuple

from bounded_returns import (
    BEFORE, INSIDE, G, I, K, Limit, P, S, Search, Term, arrow, b,
    domains, fst, g, inhabit, lam, normal, o, observer, order, p, snd, validate)
from replay import J, pack
from support import check_row


def abstract(x, t):
    return Term(arrow(x.ty, t.ty), 'lam', x, t)


def before(level, args):
    # In an inside input first erase g, then set p to g I.
    if level == BEFORE:
        return tuple(args)
    assert level == INSIDE

    def convert(t):
        if t.head == 'var':
            if t is g:
                return lam([S], lambda _: b)
            return g(I) if t is p else t
        if t.head == 'lam':
            return abstract(t.args[0], convert(t.args[1]))
        return convert(t.args[0])(convert(t.args[1]))
    return tuple(convert(v) for v in args)


def verify(answer, rows, *, packed=True):
    tests = []
    for level, args in rows:
        body = answer(*args)
        if level == INSIDE:
            body = g(abstract(p, body))
        trial = abstract(b, abstract(g, body))
        check_row(trial, True)
        tests.append(trial)
    if packed:
        assert normal(pack(tests)) == normal(J)
    return len(tests)


def trees(slots):
    """Three leaves. The spare and two distinct holes."""
    yield from (0, 1, 2)
    for i, s in slots:
        rest = tuple(pair for pair in slots if pair[0] != i)
        for arms in product(trees(rest), repeat=s):
            yield (i, arms)


def arity_tree_count(callback):
    counts = {0: 3}
    arities = tuple(len(domains(slot)) for slot in domains(callback))

    def count(mask):
        if mask not in counts:
            counts[mask] = 3 + sum(count(mask ^ (1 << i))**s
                                    for i, s in enumerate(arities) if mask & (1 << i))
        return counts[mask]
    return count((1 << len(arities))-1)


def literal(head, shape, leaves):
    def callback(ty, tree):
        def build(xs, node):
            if isinstance(node, int):
                return leaves[node]
            j, arms = node
            return xs[j](*(build(xs, a) for a in arms))
        return lam(domains(ty), lambda *xs: build(xs, tree))
    return head(*(callback(ty, t) for ty, t in zip(domains(head.ty), shape)))


class Plan(NamedTuple):
    status: str
    groups: tuple = ()
    candidates: tuple = ()
    order: tuple = ()
    witness: object = None
    probes: int = 0


def search(types, rows, *, pure=False, fuel=1_000_000):
    """Return a gate order or distinguish three kinds of failed search.

    IMPOSSIBLE includes a direct failure of inhabitation in pure mode.
    SEPARABLE is outside the criterion. NO_ORDER is inconclusive for
    unrestricted matching. UNKNOWN is a resource cutoff.
    """
    if not __debug__:
        raise RuntimeError('run without -O')
    types = tuple(types)
    rows = [(level, tuple(args)) for level, args in rows]
    if any(order(t) > 4 for t in types):
        raise ValueError('order at most four at a parameter')
    try:
        return solve(types, rows, pure, Search(fuel))
    except (Limit, RecursionError):
        return Plan('UNKNOWN')


def solve(types, rows, pure, engine):
    ty = arrow(*types, o)
    filler = inhabit(ty) if pure else None
    if pure and filler is None:
        return Plan('IMPOSSIBLE')
    engine.types = types
    original = [engine.input(w, ts) for w, ts in rows]
    data = [before(*r) for r in rows]
    tables = [engine.input(BEFORE, args)[1] for args in data]
    keys = [(a.erased, a.shifted) for a in tables]
    groups = tuple(tuple(j for j, val in enumerate(keys) if val == key)
                   for key in dict.fromkeys(keys))
    assert all(x.shifted == y.shifted for (_, x), y in zip(original, tables))
    probes = 0
    options = [[] for _ in groups]
    for i, ty0 in enumerate(types):
        count = 1
        for cb in domains(ty0):
            count *= arity_tree_count(cb)
        engine.tick(count)
        lists = [trees(tuple((j, len(domains(s))) for j, s in enumerate(domains(cb))))
                 for cb in domains(ty0)]
        x = Term(ty0, 'var')
        z, w = Term(o, 'var'), Term(o, 'var')
        active = [engine.value(a[i], {b: 0, g: observer}) for a in data]
        dark = [engine.value(a[i], {b: 0, g: lambda _: 0}) for a in data]
        for shape in product(*lists):
            term = literal(x, shape, (b, z, w))
            # At a dark input the answer is b or one of the two holes.
            values = [engine.value(term, {x: d, b: 0, z: 1, w: 2}) for d in dark]
            probes += 1
            if 1 in values and 2 in values:
                return Plan('SEPARABLE', groups, probes=probes)
            passing = {j for j, group in enumerate(groups) if all(values[k] for k in group)}
            answered = [engine.value(term, {x: a, b: 0, z: 0, w: 0}) == 1 for a in active]
            for j, group in enumerate(groups):
                if all(answered[k] for k in group):
                    assert j not in passing
                    options[j].append((i, shape, passing))
    heads = tuple(frozenset(i for i, _, _ in opts) for opts in options)
    left = list(range(len(groups)))
    path = []
    while left:
        step = next(((j, i, shape) for j in left for i, shape, passing in options[j]
                     if set(left) - {j} <= passing), None)
        if step is None:
            disjoint = all(heads[i].isdisjoint(heads[j]) for i, j in combinations(left, 2))
            status = 'IMPOSSIBLE' if disjoint or any(not heads[j] for j in left) else 'NO_ORDER'
            return Plan(status, groups, heads, tuple(path), probes=probes)
        path.append(step)
        left.remove(step[0])

    def build(*xs):
        spare = filler(*xs) if pure else b
        t = spare
        for _, i, shape in reversed(path):
            t = literal(xs[i], shape, (spare, t, t))
        return t
    answer = lam(types, build)
    validate(answer, set() if pure else {b})
    verify(answer, rows, packed=False)
    return Plan('CHAIN', groups, heads, tuple(path), answer, probes)


def same_shift():
    """Two erasures agree inside, yet admit no ordering even when grouped."""
    c = arrow(S, S, o)
    return [
        (lam([c], lambda k: k(I, K(k(K(b), I)))), lam([S,S], lambda x,y: g(x))),
        (lam([c], lambda k: k(K(k(I, K(b))), I)), lam([S,S], lambda x,y: g(y))),
        (lam([c], lambda k: g(lam([o], lambda v: k(K(k(I,K(v))), K(b))))),
         lam([S,S], lambda x,y: x(y(b))))]


def different_shifts():
    """Shared occurrence needed, even with three different dark shifts."""
    c = arrow(P, S, o)
    return [
        (lam([c], lambda k: k(fst,K(b))), lam([P,S], lambda f,r: g(lam([o],lambda v: f(v,b))))),
        (lam([c], lambda k: k(K(K(b)),K(k(snd,I)))),
         lam([P,S], lambda f,r: r(g(lam([o],lambda v: f(b,v)))))),
        (lam([c], lambda k: k(K(K(b)),I)), lam([P,S], lambda f,r: g(r)))]


def examples():
    assert search([], []).status == 'CHAIN'
    assert search([], [], pure=True).status == 'IMPOSSIBLE'
    assert search([], [(BEFORE, ())]).status == 'IMPOSSIBLE'
    assert search([P, o, o], [(BEFORE, [fst, g(I), b]),
                                (INSIDE, [snd, b, p])]).status == 'SEPARABLE'
    # Two choices of under-g input, with identical erasures.
    a = lam([S], lambda s: g(s))
    r = search([G], [(BEFORE, [a]), (BEFORE, [lam([S], lambda s: g(I))])], pure=True)
    assert r.status == 'CHAIN' and r.groups == ((0,1),)
    mixed = [(BEFORE, [lam([o],lambda _:g(I)), b]), (INSIDE, [I,p])]
    assert search([S,o], mixed, pure=True).status == 'CHAIN'
    assert search([S,o], mixed, fuel=0).status == 'UNKNOWN'
    for supplies, shifts in ((same_shift(), 2), (different_shifts(), 3)):
        types = tuple(y.ty for y in supplies[0])
        rows = [(BEFORE, a) for a in supplies]
        engine = Search(1_000_000)
        engine.types = types
        assert len(set(engine.input(*r)[1].shifted for r in rows)) == shifts
        result = search(types, rows, pure=True)
        assert result.status == 'NO_ORDER' and len(result.groups) == 3
        witness = lam(types, lambda y,e: y(e))
        assert order(witness.ty) == 5
        verify(witness, rows)
        print('shifts, classes, literal probes, source options, solution:',
              shifts, len(result.groups), result.probes, result.candidates, 'y e')


def unary_controls():
    """Compare direct literal tests with syntax chosen by the budget solver."""
    from bounded_returns import require, run
    # Two unary operation parameters and a ground parameter. No local costs.
    modes = [K(b), K(g(I)), I]
    data = [(BEFORE, (x, y, c)) for x, y, c in product(modes, modes, [b, g(I)])]
    counts = {}
    for subset in combinations(data, 3):
        r = search([S, S, o], subset)
        counts[r.status] = counts.get(r.status, 0) + 1
        # For unary operations every successful term is already a word.
        # One call can give a constant hit on more than one class.
        trial = run([S, S, o], subset, 0)
        assert trial.status != 'UNKNOWN' and r.status != 'SEPARABLE'

        def word_hits(vs, word, ground):
            for j in word:
                if vs[j] is not I:
                    return vs[j] is modes[1]
            return ground and vs[2] is not b

        words = [word for i in range(3) for word in permutations((0,1),i)]
        ok = any(all(word_hits(vs, word, ground) for _,vs in subset)
                 for word in words for ground in (False, True))
        assert ok == (trial.status == 'FOUND')
        if r.status == 'CHAIN':
            assert trial.status == 'FOUND'
        elif r.status == 'IMPOSSIBLE':
            assert trial.status == 'EMPTY_AT_CAP'
        elif trial.status == 'FOUND':
            counts['found sharing'] = counts.get('found sharing', 0) + 1
    print('triples of unary and ground inputs:', counts)
    for rows in (same_shift(), different_shifts()):
        types = tuple(v.ty for v in rows[0])
        typed = [(BEFORE, vs) for vs in rows]
        verdict = require(types, typed, 5, pure=True)
        print('three-input shared example, cut:', verdict.minimum)


if __name__ == '__main__':
    examples()
    unary_controls()
