"""Small typed callback tables for the check of §23.2. Python 3.9+.

Use the original syntax and observers. Generate denotable profiles by
unrestricted repeated reads of the slots, without Search.callback or its
slot deletion rule. Check every profile against its lambda representative.
"""
from functools import lru_cache
from itertools import product
from math import prod

from bounded_returns import (G, I, S, Term, arrow, b, domains, g, lam, o,
                             order, p, validate)
from lists_prepare import replace
from support import exact

D, H = 0, 1                   # i+2 selects argument i (zero-based)
DEAD = lam([S], lambda _: b)


def observe(t, w):
    """Close a ground expression by binding exactly the designated names."""
    assert t.ty == o
    if w:
        t = g(Term(S, 'lam', p, t))
    return exact(Term(arrow(o, G, o), 'lam', b, Term(arrow(G, o), 'lam', g, t)))


def slot(s, x, w):
    return lam((o,)*s, lambda *zs: b if x == D else (p if w else g(I))
               if x == H else zs[x-2])


def erase(xs):
    return tuple(D if x == H else x for x in xs)


def grid(ty):
    sizes = tuple(len(domains(c))+2 for c in domains(ty))
    assert order(ty) <= 3 and prod(sizes) <= 128
    return tuple(product(*(range(n) for n in sizes)))


def emit(tree, vs, pin):
    if tree == 'b':
        return b
    if tree == 'p':
        return pin
    name, kids = tree
    if name == 'g':
        return g(lam([o], lambda v: emit(kids, vs, v)))
    return vs[name](*(emit(u, vs, pin) for u in kids))


@lru_cache(None)
def profiles(ty, w):
    """Pairs of bitsets (current, inside) and typed representatives."""
    pts = grid(ty)
    full = (1 << len(pts))-1
    pool = {(0, 0): 'b'}
    if w:
        pool[full, full] = 'p'
    else:
        # At g only its own binder can hit. Old hit slots shift to misses.
        shift = [pts.index(erase(v)) for v in pts]
        for (_, mask), tree, _ in profiles(ty, 1):
            now = sum(((mask >> k) & 1) << i for i, k in enumerate(shift))
            pool.setdefault((now, 0), ('g', tree))

    # A slot at H returns the hit. At projection j only child j matters.
    # Group that child's options by the bits visible on this arm.
    while True:
        old = len(pool)
        for j, c in enumerate(domains(ty)):
            def mask(x):
                return sum(1 << i for i, v in enumerate(pts) if v[j] == x)
            options = []
            for a in range(len(domains(c))):
                arm = mask(a+2)
                choices = {}
                for (x, y), tree in pool.items():
                    choices.setdefault((arm & x, arm & y), tree)
                options.append(choices.items())
            assert prod(map(len, options)) <= 10000
            for children in product(*options):
                hit = mask(H)
                key = tuple(hit + sum(v[k] for v, _ in children) for k in (0, 1))
                pool.setdefault(key, (j, tuple(u for _, u in children)))
        if len(pool) == old:
            break

    out = []
    for key, tree in pool.items():
        t = lam(domains(ty), lambda *vs: emit(tree, vs, p))
        validate(t, {b, p} if w else {b, g})
        for v, expected in zip((w, 1), key):
            actual = 0
            for i, xs in enumerate(pts):
                args = (slot(len(domains(c)), x, v) for c, x in zip(domains(ty), xs))
                if observe(t(*args), v):
                    actual |= 1 << i
            assert actual == expected
        out.append((key, tree, t))
    return tuple(out)


@lru_cache(None)
def tests(ty, w):
    """One bit per tuple of denotable callbacks. Keep literal probe names."""
    choices = tuple(profiles(c, w) for c in domains(ty))
    assert prod(map(len, choices)) <= 4096
    tuples = tuple(product(*choices))
    args = tuple(tuple(t for _, _, t in ts) for ts in tuples)
    probes = {}
    for j, c in enumerate(domains(ty)):
        for i, xs in enumerate(grid(c)):
            if xs.count(H) <= 1:
                probes[j, xs] = sum(1 << n for n, ts in enumerate(tuples)
                                    if ts[j][0][int(H in xs)] & (1 << i))
    return args, probes


def value(t, w):
    if order(t.ty) <= 2:
        n = len(domains(t.ty))
        if observe(t(*([b]*n)), w):
            return H
        for i in range(n):
            if observe(t(*(b if j != i else p if w else g(I) for j in range(n))), w):
                return i+2
        return D
    args, _ = tests(t.ty, w)
    return sum(1 << j for j, vs in enumerate(args) if observe(t(*vs), w))


def request(types, w, args):
    assert w in (0, 1) and tuple(t.ty for t in args) == types
    for t in args:
        validate(t, {b, g, p} if w else {b, g})
    dark = tuple(replace(t, {g: DEAD, p: b}) for t in args)
    return (w, tuple(value(t, w) for t in args), tuple(value(t, w) for t in dark),
            tuple(value(t, 1) for t in dark))
