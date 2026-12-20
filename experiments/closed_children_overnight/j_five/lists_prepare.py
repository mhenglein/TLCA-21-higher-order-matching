"""Tests of the interfaces in Theorem 23.1. Python 3.9+.

Inputs designate b, g and p by variable identity. The spare available
to a candidate can be replaced without rewriting its arguments.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from bounded_returns import (G, I, K, P, S, Term, arrow, b, domains, g,
                             inhabit, lam, normal, o, order, p, validate)
from rows import read
from support import check_row
from uniform import pull, recover, supply, types


def replace(t, env):
    """Simultaneous capture-free substitution. Freshen even unused binders."""
    if t.head == 'var':
        r = env.get(t, t)
        assert r.ty == t.ty
        return r
    f, a = t.args
    if t.head == 'app':
        return replace(f, env)(replace(a, env))
    assert t.head == 'lam'
    return lam([f.ty], lambda x: replace(a, {**env, f: x}))


def lower(t):
    # Do not erase the g introduced *in* the replacement for p.
    return replace(t, {g: lam([S], lambda _: b), p: g(I)})


def row(t, w):
    assert t.ty == o
    validate(t, {b, g, p} if w else {b, g})
    return read(lambda z, h, q: replace(t, {b: z, g: h, p: q}), w)


def check(t, w, expected):
    check_row(row(t, w), expected)


@lru_cache(None)
def shapes(size):
    if not size:
        return (o,)
    return tuple((a, r) for i in range(size)
                 for a in shapes(i) for r in shapes(size-1-i))


def closure(goal):
    """Inhabitation by the actual finite (context, goal) proof rules."""
    root = (frozenset(), goal)
    work, rules = [root], {}
    while work:
        v = work.pop()
        if v in rules:
            continue
        gamma, t = v
        if t == o:
            rules[v] = [[(gamma, a) for a in domains(head)] for head in gamma]
        else:
            rules[v] = [[(gamma | {t[0]}, t[1])]]
        work.extend(x for rule in rules[v] for x in rule)
    live = set()
    while True:
        more = {v for v in rules if any(all(x in live for x in rule) for rule in rules[v])}
        if more <= live:
            return root in live
        live.update(more)


def inhabitants(stats):
    # Compare the context closure with the one-atom construction in
    # bounded_returns.inhabit. Check the actual closed long inhabitants.
    for size in range(7):
        for ty in shapes(size):
            if order(ty) > 5:
                continue
            witness = inhabit(ty)
            assert closure(ty) == (witness is not None)
            stats["types"] += 1
            if witness is not None:
                assert witness.ty == ty
                validate(witness, set())
                assert normal(witness)[0] == ty
                stats["inhabited"] += 1
            # The empty list admits b in the spare convention at every type.
            blank = lam(domains(ty), lambda *_: b)
            assert blank.ty == ty
            validate(blank, {b})
    assert not closure(o) and not closure(G) and closure(S)
    # A nonempty request without arguments always misses.
    for w in (0, 1):
        check(b, w, False)
    # The one before request at G with argument K(g I) has a spare answer.
    check(lam([S], lambda h: h(b))(K(g(I))), 0, True)
    # If z is available at the original type, the spare can be removed.
    a = arrow(G, o, o)
    assert closure(a) and inhabit(a) is not None
    for m in range(1, 7):
        c = arrow(*([P]*m), o)
        u = arrow(c, o)
        left = lam([o, o], lambda x, y: x)
        seed = lam([c], lambda k: k(*([left]*m)))
        assert seed.ty == u and closure(u) and not closure(arrow(u, o))
        validate(seed, set())
        stats["packed_uninhabited"] += 1

    # This spare sits below a local ground binder. Insert an expression
    # referring to the outer z. Rebinding z to the local would be unsound.
    hbody = lambda h, z: h(lam([o], lambda v: b))
    original = lam([G, o], hbody)
    pure = lam([G, o], lambda h, z: replace(hbody(h, z), {b: z}))
    validate(pure, set())
    for w in (0, 1):
        hit = (g(I), p)[w]
        heads = (g, lam([S], lambda f: f(hit)), lam([S], lambda f: hit))
        for i, z in product(range(3), (b, hit)):
            # g inside misses unconditionally. Applying the second head
            # gives the old b, then the new z. The final head ignores f.
            for term, y in ((original, b), (pure, z)):
                expected = i == 2 or (i == 1 and y is hit)
                check(term(heads[i], z), w, expected)
                stats["removal_rows"] += 1
    # Substituting a free term beneath the very same binder identity
    # must leave that free variable uncaptured.
    plug = Term(o, 'var')
    old = lam([o], lambda _: plug)
    fresh = replace(old, {plug: old.args[0]})
    assert fresh.args[1] is old.args[0] and fresh.args[0] is not old.args[0]
    validate(fresh, {old.args[0]})


def quotient(stats):
    # After erasing g, every closed inside h : G has long form
    # lambda s. s^n a, with a=b or p. M and N agree on all of them.
    M = lam([G], lambda h: h(I))
    N = lam([G], lambda h: h(K(h(I))))
    assert M.ty == N.ty == arrow(G, o) and order(M.ty) == 4
    assert order(arrow(M.ty, G, o)) == 5
    check(lower(M)(g), 0, True)
    check(lower(N)(g), 0, False)
    # Lowering the WHOLE tuple at a body which cannot mention g or p.
    body = lam([M.ty, G], lambda y, h: y(h))
    ts = (M.ty, G)
    m, _, u = types(ts)
    candidate = lam([u, o], lambda x, z: body(
        *(recover(x, i, t, z) for i, t in enumerate(ts))))
    prefix, depth = pull(m, candidate)
    assert depth > 0
    for n, a in product(range(8), (b, p, g(I))):
        def apply(s):
            v = a
            for _ in range(n):
                v = s(v)
            return v
        h = lam([S], apply)
        for y in (M, N):
            check(body(y, h), 1, a is p)
            lowered = lower(y), lower(h)
            check(body(*lowered), 0, a is p)
            Y = supply(ts, lowered, b)
            check(candidate(Y, b), 0, a is p)
            check(prefix(Y, b), 0, a is p)
            stats["inside_tuples"] += 1
    for y in (M, N):
        check(body(y, g), 1, False)
        check(body(lower(y), lower(g)), 0, False)
        check(body(lower(y), g), 0, y is M)  # Deliberately wrong mixed levels.
    check(lower(p), 0, True)
    check(lower(g(I)), 0, False)
    check(lower(g(K(p))), 0, False)
    check(lower(lam([o], lambda x: x)(p)), 0, True)
    # An answer with access to the fresh observation name would be invalid.
    try:
        validate(lam([o], lambda _: p), {b})
    except ValueError:
        pass
    else:
        raise AssertionError("observation leaked into an answer")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions")
    totals = Counter()
    inhabitants(totals)
    quotient(totals)
    print(dict(sorted(totals.items())))
