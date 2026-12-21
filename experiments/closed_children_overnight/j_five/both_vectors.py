"""The vector construction (DC1) in §23.3. Python 3.9+.

Check concrete simply typed terms, the three-parameter version and the
one-parameter encoding, and controls for the lower bound. No claim of
an exhaustive search for the minimum of these lists.
"""
import sys
from itertools import combinations, islice, product

from both_antichain import C, D, compose
from both_landmarks import equation_check
from bounded_returns import (G, I, K, P, S, arrow, b, fst, g, lam,
                             normal, o, order, snd, validate)
from crossing import iterative
from lists_prepare import replace
from prefix_equation import cost
from uniform import const, recover, supply, types

D1 = K(b)
LR = (fst, snd)


def parameters(k):
    n = 2**k
    block = [S]+[P]*k+[S]*n
    rr = [P]*k+[S]+[P]*n
    z = arrow(arrow(*block, o), o)
    y = arrow(S, C, o)
    r = arrow(*rr, o)
    return z, y, r


def bits(i, k):
    return [int(x) for x in format(i, '0'+str(k)+'b')]


def row(l, k, case, mask=0, turn=0):
    n = 2**k
    codes = tuple(islice(combinations(range(l), l//2), k))
    assert len(codes) == k and l >= 2
    included = [i for i in range(k) if mask in codes[i]]
    zty, _, _ = parameters(k)

    def z(c):
        if case == 'vector':
            def step(i, x):
                signals = [K(x) if h == i else D1 for h in range(n)]
                return c(I, *[LR[d] for d in bits(i, k)], *signals)
            def test(v):
                for i in reversed(range(n)):
                    v = step(i, v)
                return v
            return g(lam([o], test))
        start = K(g(I)) if case == 'entry' else I
        heads = [LR[turn] if case == 'bits' and i in included else D for i in range(k)]
        return c(start, *heads, *([I if case == 'connection' else D1]*n))

    def y(e, c):
        if case == 'left':
            return c(fst, I)
        if case == 'right':
            return c(snd, D1)
        if case == 'ring':
            return c(lam([o, o], lambda u, v: c(D, K(u))), I)
        if case == 'connection':
            return c(lam([o, o], lambda x, t: e(x)), I)
        if case == 'vector':
            return c(const(e(b)), D1)
        return c(D, D1)

    def r(*args):
        hs, w, vs = args[:k], args[k], args[k+1:]
        def side(f, d):
            return lam([o], lambda x: f(b, x) if d else f(x, b))
        if case == 'vector':
            def dispatch(i, ix):
                if i == k:
                    return vs[ix](b, b)
                return hs[i](dispatch(i+1, 2*ix), dispatch(i+1, 2*ix+1))
            return dispatch(0, 0)
        if case == 'entry':
            return b
        if case == 'bits':
            return g(lam([o], lambda u: compose([side(hs[i], turn) for i in included], u)))
        ops = [side(v, case == 'right') for v in vs]
        if case == 'ring':
            return w(compose(ops, g(I)))
        assert case in ('left', 'right', 'connection')
        return g(lam([o], lambda v: compose(([w] if case == 'left' else [])+ops, v)))

    return (lam([zty[0]], z), lam([S, C], y), lam([P]*k+[S]+[P]*n, r))


def inputs(l, k):
    for name in ('entry', 'left', 'right', 'ring', 'connection', 'vector'):
        yield name, row(l, k, name)
    for mask, turn in product(range(l), range(2)):
        yield ('bits', mask, turn), row(l, k, 'bits', mask, turn)


def program(k, variant='good'):
    n = 2**k
    cond = [S]+[P]*k+[S]*n
    def build(z, y, r):
        def first(u, *rest):
            a, zs = rest[:k], rest[k:]
            def step(i, fs, ws):
                if i == n:
                    h = list(a)
                    if variant == 'fixed':
                        h[0] = fst
                    w = lam([o], lambda x: compose(ws, x))
                    vs = [f if f is not None else lam([o, o], lambda x, t:
                          y(zs[j], lam([P, S], lambda f, w0: f(x, t))))
                          for j, f in enumerate(fs)]
                    return r(*h, w, *vs)
                if i == n-1 and variant == 'internal':
                    return step(i+1, fs+[None], ws)
                if i == n-1 and variant == 'shared':
                    return step(i+1, fs+[fs[0]], ws)
                if variant == 'dynamic':
                    # One wire computes its choice from *all* the bits.
                    def route(t):
                        def walk(j, v):
                            if j == k:
                                return zs[v](t)
                            return a[j](walk(j+1, 2*v), walk(j+1, 2*v+1))
                        return walk(0, 0)
                    return y(lam([o], route), lam([P, S], lambda f, w:
                             step(n, [f]*n, [w])))
                return y(zs[i], lam([P, S], lambda f, w: step(i+1, fs+[f], ws+[w])))
            return u(step(0, [], []))
        return z(lam(cond, first))
    return lam(parameters(k), build)


def packed(k, body):
    ts = parameters(k)
    m, _, u = types(ts)
    assert m == 2**k+k+2
    return lam([u, o], lambda y, z: body(*(recover(y, i, t, z) for i, t in enumerate(ts))))


def replay(l, k, joint=True):
    ts = parameters(k)
    n = 2**k
    cases = list(inputs(l, k))
    assert len(cases) == 2*l+6
    us = [supply(ts, args, b) for _, args in cases]
    for v in us:
        validate(v, {b, g})
        assert order(v.ty) == 4

    def go(name, d):
        a = program(k, name)
        x = packed(k, a)
        validate(a, set())
        validate(x, set())
        assert order(x.ty) == order(a.ty) == 5
        assert cost(x) == d
        if n <= 8:
            dec = lam(ts+(o,), lambda *args: x(supply(ts, args[:-1], args[-1]), args[-1]))
            ref = lam(ts+(o,), lambda *args: a(*args[:-1]))
            validate(dec, set())
            assert normal(dec) == normal(ref)

        def hits(v):
            term = lam([o, G], lambda z, h: replace(v, {b: z, g: h}))
            return iterative(term, limit=15_000_000)
        failed = set()
        for (case, args), u in zip(cases, us):
            ok = hits(a(*args))
            assert hits(x(u, b)) == ok, (name, case)
            if not ok:
                failed.add(case)
        print(name, d, sorted(failed, key=str))
        if name == 'fixed':
            assert {f for f in failed if isinstance(f, str)} == {'vector'}
            assert {f for f in failed if not isinstance(f, str)} == {
                ('bits', i, 1) for i in range(l//2)}
        else:
            assert failed == {'good': set(), 'internal': {'ring'},
                              'dynamic': {'connection'}, 'shared': {'vector'}}[name]
        return x

    print('requests', len(us), 'bits', k, 'slots', n+k+2)
    sol = go('good', n+2)
    local = go('internal', n+2)
    dup = go('shared', n+1)
    dyn = go('dynamic', 3)
    go('fixed', n+2)
    if joint:
        equation_check(us, sol, dyn, n+2, extra_controls=(local, dup),
                       product_limit=16_000_000)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    sys.setrecursionlimit(max(6500, sys.getrecursionlimit()))
    for i in range(1, 7):
        replay(min(4, max(2, i)), i)
