"""Sections 23.5-7. Pure completion and the lower source probes.
Python 3.9+, standard library, ../check.py. Run without -O.
"""
from itertools import product

from bounded_returns import (G, I, K, P, S, arrow, b, domains, fst, g,
                             inhabit, lam, o, order, require, snd, validate)
from branch_sites import trees
from equation_roundtrip import equal
from lists_prepare import check


def completion():
    hi = K(g(I))
    low = K(b)
    d0 = lam([S], lambda _: b)
    c = arrow(S, o, o)
    y, d = arrow(G, o), arrow(c, o)
    y0 = lam([G], lambda _: g(I))
    d1 = lam([c], lambda _: b)
    assert order(y) == order(d) == 4
    assert all(inhabit(t) is None for t in (o, G, d, arrow(S, o)))
    assert all(inhabit(t) is not None for t in (P, S, c, y))
    for spare in (True, False):
        def a(r, f, h, u):
            z = b if spare else u(I)
            return r(f(z), h(z))

        def z(u):
            return b if spare else u(lam([S, o], lambda s, x: x))

        examples = [
            (lam([P, S, S, G], a), [(fst, hi, low, d0), (snd, low, hi, d0)]),
            (lam([y, d], lambda h, u: h(lam([S], lambda s: z(u)))), [(y0, d1)]),
            (lam([S, d], lambda f, u: f(z(u))), [(hi, d1)])]
        for t, table in examples:
            validate(t, {b} if spare else set())
            for row in table:
                check(t(*row), 0, True)
            require(domains(t.ty), [(0, q) for q in table], 0, pure=not spare)
    print('pure and spare completions', 2*len(examples), 'cut cost zero')


def projections(k):
    return [lam([o]*k, lambda *xs: xs[i]) for i in range(k)]


def rebuild(c, arities):
    # Build the q_sigma at the supplied c. Use 0 for an unassigned position.
    fs = [projections(k) for k in arities]

    def probe(state):
        def body(*zs):
            args = [fs[i][j-1] if j else lam([o]*arities[i], lambda *xs: zs[i])
                    for i, j in enumerate(state)]
            return c(*args)
        return lam([o]*len(arities), body)

    qs = {s: probe(s) for s in product(*(range(k+1) for k in arities))}

    def body(*slots):
        def at(s):
            args = []
            for i, j in enumerate(s):
                if j:
                    args.append(b)
                else:
                    args.append(slots[i](*(at(s[:i]+(a+1,)+s[i+1:])
                                            for a in range(arities[i]))))
            return qs[s](*args)
        return at((0,)*len(arities))
    return lam(domains(c.ty), body)


def probes():
    count = extra = 0
    for shape in ((), (0,), (2,), (3, 0), (2, 1, 0), (2, 2)):
        types = [arrow(*([o]*(k+1))) for k in shape]

        def quote(t, *slots):
            return b if t == 0 else slots[t[0]](*(quote(u, *slots) for u in t[1:]))
        for t in trees(shape, inside=False):
            c = lam(types, lambda *slots: quote(t, *slots))
            rebuilt = rebuild(c, shape)
            # Stronger than a finite list of hits for these reduced, dark trees.
            assert equal(rebuilt, c, (b,)), (shape, t)
            count += 1
    # Repeated probes must observe the first *unassigned* occurrence.
    c = lam([P, S, o], lambda f, u, x: f(u(f(x, b)), f(b, x)))
    rebuilt = rebuild(c, (2, 1, 0))
    assert not equal(c, rebuilt, (b,))
    for f, u, x in product((fst, snd, K(K(g(I))), K(K(b))), (I, K(b), K(g(I))), (b, g(I))):
        assert equal(c(f, u, x), rebuilt(f, u, x), (g, b))
        extra += 1
    print('reduced dark trees', count, 'repeated-read tests', extra)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    completion()
    probes()
