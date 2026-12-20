"""Typed replay controls for Sections 5, 8 and 9 of order-five-j.tex.

An older environment has two binary slots in the head and two unary guards
in the callback. We vary both the written body and this environment.
One binary and one unary formal slot, each used at most once per branch.
Standard library, Python 3.9+. Run with python3 -B and assertions enabled.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from replay import G, I, K, S, lam, normal, o, order
from rows import C, P, Y, left, right

D, H, L, R = range(4)       # constant miss, hit, left (or identity), right
F, U, OBS = range(3)       # slots f, u and the observer g
ARITY = (2, 1)
BASE = tuple(product(range(4), range(3)))
ENVS = tuple(product((D, L, R), (D, L, R), (D, L), (D, L)))
FULL = tuple(product((L, R), (L, R), (L,), (L,)))


def trees(slots, before):
    """b, the observer with its argument, or the locally bound variable."""
    yield D
    if before:
        for t in trees(slots, False):
            yield OBS, t
    else:
        yield H
    for s in slots:
        rest = tuple(r for r in slots if r != s)
        for children in product(trees(rest, before), repeat=ARITY[s]):
            yield (s, *children)


def paths(t, path=()):
    if (isinstance(t, int) and t == H) or not any(s == OBS for s, _ in path):
        yield path      # outside g including the whole g leaf, or a bound return
    if isinstance(t, tuple):
        for i, child in enumerate(t[1:]):
            yield from paths(child, path + ((t[0], i),))


def guarded(s, i):
    return s == U or (s == F and i == 0)


def head(c, a, d):
    # One physical argument c, used again inside an argument of c.
    return c(a, lam([o], lambda z: c(d, K(z))))


def tagged(t, e, before):
    """Normalize with a separate free unary at each written position."""
    names = tuple(paths(t))

    def apply(b, obs, *tags):
        p = b if before else obs
        binary = K(K(b)), K(K(p)), left, right
        unary = K(b), K(p), I
        tag = dict(zip(names, tags))

        def body(f, u):
            def rec(v, path, z, guard=None):
                if v in (D, H):
                    term = b if v == D else z
                elif v[0] == OBS:
                    term = obs(lam([o], lambda x: rec(v[1], path + ((OBS, 0),), x))) if before else b
                else:
                    s = v[0]
                    term = (f, u)[s](*(rec(w, path + ((s, i),), z,
                                            unary[e[2+s]] if guarded(s, i) else None)
                                        for i, w in enumerate(v[1:])))
                if guard is not None:
                    term = guard(term)
                return tag[path](term) if path in tag else term
            return rec(t, (), b)
        return head(lam([P, S], body), binary[e[0]], binary[e[1]])

    def word(v):
        out = []
        while 2 <= v[0] < 2 + len(names):
            out.append(names[v[0]-2])
            v, = v[1]
        return tuple(out), v

    result = normal(lam([o, G if before else o] + [S]*len(names), apply))[1]
    outer, rest = word(result)
    if not before:
        assert rest in ((D, ()), (H, ()))
        return outer, rest[0]
    if rest[0] != 1:
        return None
    arg, = rest[1]
    inner, end = word(arg)
    if end != (2 + len(names), ()):
        return None
    assert inner[-1][:len(outer[-1])+1] == outer[-1] + ((OBS, 0),)
    return outer, inner


def hit(t, guard, q, before):
    """One application of the callback alone. No tags or head reduction."""
    inner = False
    while isinstance(t, tuple):
        s = t[0]
        if s == OBS:
            if not before:
                return False
            inner = True
            t = t[1]
            continue
        d = q[s]
        if d in (D, H):
            return d == H and not inner
        if guarded(s, d-L) and guard[s] != L:
            return guard[s] == H and not inner
        t = t[1 + d-L]
    return t == H


def at_path(t, path):
    for s, i in path:
        assert t[0] == s
        t = t[1+i]
    return t


def literal(path):
    q = [D, D]
    for s, i in path:
        if s != OBS:
            assert q[s] == D
            q[s] = L + i
    return tuple(q)


def first(word, path):
    return next(v[len(path)][1] for v in word
                if len(v) > len(path) and v[:len(path)] == path)


class Trace(NamedTuple):
    outer: tuple
    inner: tuple
    delta: tuple
    choices: tuple
    stops: frozenset

    @property
    def rho(self):
        return self.outer[-1]

    @property
    def aligned(self):
        return self.choices == tuple(i for _, i in self.rho)


@lru_cache(None)
def trace(t, e):
    answer = tagged(t, e, True)
    if answer is None:
        return None
    outer, inner = answer
    rho = outer[-1]
    delta = literal(inner[-1])
    assert hit(t, e[2:], delta, True)
    # Keep stops at visited positions, including visits only under g.
    stops = set()
    for path in outer + inner:
        if any(s == OBS for s, _ in path):
            continue
        node = at_path(t, path)
        if isinstance(node, tuple) and node[0] != OBS:
            q = list(literal(path))
            q[node[0]] = H
            assert hit(t, e[2:], q, False)
            stops.add(tuple(q))
    assert tagged(t, e, False) == (outer, D)
    return Trace(outer, inner, delta, tuple(first(outer, rho[:i]) for i in range(len(rho))),
                 frozenset(stops))


def below(a, b):
    return all(i == D or i == j for i, j in zip(a, b))


def comparisons():
    for e in ENVS:
        for f in ENVS:
            if all(i == j or D in (i, j) for i, j in zip(e, f)):
                yield e, f, tuple(max(i, j) for i, j in zip(e, f))


def weakening():
    # A met quiet test and even a second successful application do not suffice.
    old = (U, (OBS, (F, H, D)))
    new = (F, (U, (OBS, H)), (OBS, H))
    e = L, R, L, L
    a, b = trace(old, e), trace(new, e)
    assert a.aligned and not b.aligned and a.delta == (L, L) and b.delta == (R, D)
    assert hit(new, e[2:], a.delta, True)
    assert (D, H) in a.stops and not hit(new, e[2:], (D, H), False)
    assert b.choices == (0,) and b.rho == ((F, 1),)
    # Replacing the right branch u b by b loses a visit made only under g.
    under = (F, (OBS, (U, H)), (U, D))
    cut = (F, (OBS, (U, H)), D)
    a = trace(under, e)
    assert a.aligned and (R, H) in a.stops and a.delta == (L, L)
    assert hit(cut, e[2:], a.delta, True) and hit(cut, e[2:], (H, D), False)
    assert trace(cut, e) is None
    print("negative controls: losing alignment and losing the hit")


def controls():
    family = tuple(trees((F, U), True))
    assert len(family) == 105 and len(set(family)) == len(family)
    assert order(C) == 3 and order(Y) == 4
    stats = Counter()
    for t in family:
        for e in FULL:
            visits, _ = tagged(t, e, False)
            for f in product(*[(d, D, H) for d in e]):
                shorter, _ = tagged(t, f, False)
                assert shorter == visits[:len(shorter)]
                stats["inside prefixes"] += 1
                stats["strict prefixes"] += int(len(shorter) < len(visits))

    upgrades = {}
    for e in ENVS:
        for t in family:
            a = trace(t, e)
            if a is None or not a.aligned:
                continue
            positives = {q for q in BASE if hit(t, e[2:], q, False)}
            for v in family:
                if not hit(v, e[2:], a.delta, True):
                    continue
                if not all(hit(v, e[2:], q, False) for q in a.stops):
                    continue
                b = trace(v, e)
                assert b and b.aligned and b.rho[:len(a.rho)] == a.rho
                assert below(b.delta, a.delta)
                upgrades.setdefault((e, v), []).append((t, a))
                stats["met stop menus"] += 1
                stats["extra edges"] += len(b.rho) - len(a.rho)
                if not all(hit(v, e[2:], q, False) for q in positives):
                    stats["lost unrequired shift"] += 1

    for e, f, upper in comparisons():
        for v in family:
            if (e, v) not in upgrades:
                continue
            c = trace(v, f)
            if c is None:
                continue
            b = trace(v, e)
            assert b == c == trace(v, upper)
            for t, a in upgrades[e, v]:
                assert c.aligned and below(c.delta, a.delta)
                stats["replays"] += 1
                if t != v and not below(e, f) and not below(f, e):
                    stats["new body, incomparable"] += 1
                    if e[:2] != f[:2] and e[2:] != f[2:]:
                        stats["both head and guards"] += 1
    assert all(stats[k] > 0 for k in ("strict prefixes", "extra edges", "lost unrequired shift",
                                    "both head and guards"))
    print(len(family), "callback trees,", len(ENVS), "quiet environments")
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    weakening()
    controls()
