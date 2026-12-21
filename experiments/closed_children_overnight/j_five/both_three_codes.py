"""All three exits after packing, §23.3. Python 3.9+ without -O.

Use the actual two-slot operations. Keep one observer per allocation for
the direct normalization check. The lower bound is an ordinary proof.
Letters 2*a, 2*a+1 mean Y,X at name a. Groups are zero based.
"""
from collections import Counter
import sys

from both_codes import (B, BB, C, F, FIVE, M, answer, node, packing, seen,
                        source_at, supply, swap, words)
from both_landmarks import equation_check
from bounded_returns import G, P, b, g, lam, normal, o, order, validate
from crossing import iterative
from lists_prepare import replace, row
from prefix_equation import cost
from prefix_three import emit


def lists(a, s):
    return tuple(tuple(2*a+u for u in w) for w in words(s-a))


def plan(s):
    names, t = [], {}
    for a in range(s):
        for r in range(3):
            start = len(names)
            for w in lists(a, s):
                h = t[a, r, w] = len(names)
                names.append(w[-1]//2 if w else a)
                for p in range(2*a+2, w[-1] if w else 0):
                    if p not in w:
                        assert start <= t[a, r, seen(w, p)] < h
            for w in lists(a, s):
                if w:
                    assert t[a, r, w] < t[a, r, w[:-1]]
            assert t[a, r, ()] == start+4**(s-1-a)-1
    assert len(names) == len(t) == 4**s - 1
    tree = None
    for a in reversed(range(s)):
        q, i, k = (t[a, r, ()] for r in range(3))
        back = node(t[a-1, 2, ()], 0) if a else None

        def side(r, v=(), u=2*a+2):
            if u < 2*s:
                left = v+(u,)
                return node(t[a, r, left], (u ^ 1) & 1,
                            side(r, left, u+1), side(r, v, u+1))
            z = v[-1] if v else 2*a
            early, late = None if r else back, None
            for p in range(2*a+2, 2*s):
                if p in v:
                    continue
                j = t[a, r, seen(v, p)]
                old = early if p < z else late
                pair = (old, None) if (p ^ 1) in v else (None, old)
                if p < z:
                    early = node(j, p & 1, *pair)
                else:
                    late = node(j, p & 1, *pair)
            if r == 2:
                inner = node(i, 1, None, node(k, 0, early if v else late))
            elif r == 1:
                inner = node(i, 1, node(q, 0), early if v else late)
            else:
                inner = node(i, 1, node(q, 0, early, None if v else late))
            if not v:
                return inner
            arms = (inner, late) if (z ^ 1) in v else (late, inner)
            return node(t[a, r, v], z & 1, *arms)

        tree = node(i, 0, node(q, 1, side(0), side(1)), node(k, 1, side(2), tree))

    used = set()

    def check(v, path):
        if v is not None:
            f, left, right = v
            assert f not in path
            used.add(f[0])
            for child in (left, right):
                check(child, path | {f})
    check(tree, set())
    assert used == set(range(len(names)))
    return names, tree, t


def cases(s, t):
    for a in range(s):
        q, i, k = (t[a, r, ()] for r in range(3))
        back = t[a-1, 2, ()] if a else None
        before = (('r-', 'r-'),)*a
        for j in (1, 2, 3, 4, 6, 7, 8):
            src = (i, i, q, q, None, i, k, k)[j-1]
            other = {4: i, 6: k}.get(j)
            tail = ('DD' if j in (1, 3, 7) else 'RR',)*(s-a-1)
            swaps = (other,) if other is not None else ()
            yield ('control', a, j), before+(FIVE[j-1],)+tail, src, swaps
        if a:
            spec = before[:-1]+(('r-', '!r'), ('+ll', '+ll'))+('RR',)*(s-a-1)
            yield ('boundary', a), spec, back, (i, q)
        syms = range(2*a+2, 2*s)
        for r in range(3):
            root = (q, i, k)[r]
            f = (F+(('r-', 'l-'),))[r]
            h = (B+(('+rr', '!l'),))[r]
            hh = (BB+(('!r', 'l-'),))[r]
            for v in lists(a, s):
                def direction(x, path=v):
                    return 'l' if x in path else 'r'

                def build(control, changes, path=v, prefix=before):
                    out = list(prefix)+[control]
                    for c in range(a+1, s):
                        x, y = 2*c+1, 2*c
                        if x in changes or y in changes:
                            out.append((changes[x], changes[y]))
                        else:
                            out.append((direction(x, path)+direction(y, path)).upper())
                    return tuple(out)
                ds = {p: direction(p)+'-' for p in syms}
                if not v:
                    if not r:
                        yield ('empty', a, r), build(h, {}), root, ()
                    ctrl = (M+(('+rr', 'l!'),))[r]
                    yield ('late', a, r, ()), build(ctrl, ds), root, ()
                    continue
                j = t[a, r, v]
                z, par = v[-1], v[:-1]
                trial = {p: ds[p] if p < z else '!' if p == z else '-' for p in syms}
                yield ('witness', a, r, v), build(f, trial), j, ()
                yield ('root', a, r, v), build(h, {}), root, ()
                yield ('second', a, r, v), build(hh, {}), (i, q, i)[r], ()
                yield ('late', a, r, v), build(f, {**ds, z: 'l!'}), j, ()
                other = z ^ 1
                yield ('self', a, r, v), build(f, {z: '!l', other: '*'+ds[other]}), j, ()
                moves = {z: '!r', other: '+rr'}
                ctrl = (C+(('+rr', 'l+ll'),))[r]
                if par:
                    w = par[-1]
                    moves[w] = 'l+l'+('r' if (w ^ 1) in par else 'l')
                    if (w ^ 1) != z:
                        moves[w ^ 1] = direction(w ^ 1, par)+'-'
                parent = build(f if par else ctrl, moves, par)
                yield ('parent', a, r, v), parent, j, (t[a, r, par],)

                def install(p):
                    return {u: '+'+direction(u)+direction(u ^ 1) for u in (p, p ^ 1)}
                if a or r:
                    ctrl = (('+ll', '+ll'), ('+ll', '!r'), ('!r', 'l-'))[r]
                    prefix = before if r else before[:-1]+(('r-', '!r'),)
                    spec = build(ctrl, install(z), prefix=prefix)
                    yield ('start', a, r, v), spec, (back, q, i)[r], (j,)
                for p in range(2*a+2, z):
                    if p not in v:
                        ctrl = ('LL', 'LR', ('+rr', '+ll'))[r]
                        ops = {**install(z), **install(p), p: '!r'}
                        yield ('order', a, r, v, p), build(ctrl, ops), t[a, r, seen(v, p)], (j,)


def trace(s):
    names, tree, t = plan(s)
    q = longest = total = negative = 0
    roles = Counter()
    for key, specs, source, rev in cases(s, t):
        actual, steps = source_at(tree, names, specs)
        assert actual == source, (s, key, actual, source)
        for upper in rev:
            assert source < upper
            val = source_at(tree, names, specs, (source, upper))[0]
            assert val is None, (s, key, source, upper, val)
            negative += 1
        roles[key[0]] += 1
        q += 1
        total += steps
        longest = max(longest, steps)
    print('sources, s, calls, rows, steps, longest', s, len(names), q, total, longest)
    print('reversed orders rejected', negative, roles)
    m = sum(4**j-1 for j in range(s))
    w = sum((j-1)*4**j+1 for j in range(s))
    assert q == 12*s-1+21*m-(4**(s-1)-1)+3*w
    assert negative == 4*s-2+6*m-(4**(s-1)-1)+3*w


def explicit(s):
    m = 3
    names, tree, t = plan(s)
    ans = answer(m, names, tree)
    validate(ans, set())
    d = len(names)
    assert cost(ans) == d and order(ans.ty) == 5
    i, q = t[0, 1, ()], t[0, 0, ()]
    wrong = answer(m, names, swap(tree, q, i))
    us = []
    for key, specs, _, _ in cases(s, t):
        u = packing(m, [supply(a) for a in specs])
        validate(u, {b, g})
        assert order(u.ty) == 4
        us.append(u)
        assert iterative(row(ans(u, b), 0), limit=1_000_000), key
    print('actual terms, m, codes, cost, rows', m, s, d, len(us))
    equation_check(us, ans, wrong, d, product_limit=35_000_000)


def direct_sources(s):
    """Compare with ordinary normal forms using one observer per call."""
    names, tree, t = plan(s)

    def test(specs, candidate, labels):
        def fn(z, *gs):
            def step(fs):
                i = len(fs)
                if i == len(labels):
                    return emit(candidate, fs, z)
                u = replace(supply(specs[labels[i]]), {b: z, g: gs[i]})
                return u(lam([P, P], lambda x, y: step(fs+((x, y),))))
            return step(())
        k, kids = normal(lam([o]+[G]*len(labels), fn))[1]
        return k-1 if k > 0 and kids == ((len(labels)+1, ()),) else None

    for key, specs, source, rev in cases(s, t):
        assert test(specs, tree, names) == source, key
        for other in rev:
            labels = names.copy()
            labels[source], labels[other] = labels[other], labels[source]
            assert test(specs, swap(tree, source, other), labels) is None
    print('direct sources and reversals checked for', s)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    sys.setrecursionlimit(max(4500, sys.getrecursionlimit()))
    for size in (1, 2, 3):
        explicit(size)
        direct_sources(size)
    for size in range(1, 7):
        trace(size)
