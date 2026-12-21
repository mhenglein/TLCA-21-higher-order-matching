"""Many calls with few requests in §23.3 (AC1)–(AC2). Python 3.9+.

Use typed terms for the original parameters and for their one-supply
encoding. Check the packed answers on the *open* parameters as well as
on concrete requests. These examples do not enumerate shorter trees.
"""
from itertools import combinations, islice, permutations
from math import comb

from both_landmarks import equation_check
from bounded_returns import (G, I, K, P, S, arrow, b, fst, g, lam,
                             normal, o, order, snd, validate)
from crossing import iterative
from lists_prepare import replace
from prefix_equation import cost
from uniform import const

D = const(b)
C = arrow(P, S, o)
Y = arrow(C, o)


def labels(t):
    k = (t+1)//2
    return tuple(j for j in combinations(range(t), k) if j[0] < k <= j[-1])


def compose(ops, z):
    for op in reversed(ops):
        z = op(z)
    return z


def supplied(t, family, a):
    """Test 0 includes W. Test t is the ring."""
    if a == t:
        y = lam([C], lambda c: c(lam([o, o], lambda u, v: c(D, K(u))), I))
        r = lam([S]+[P]*len(family), lambda w, *vs: w(compose(
            [lam([o], lambda z: v(z, b)) for v in vs], g(I))))
        return [y]*len(family)+[r]
    left = a < (t+1)//2
    u = I if a == 0 else K(b)
    def alloc(j):
        return lam([C], lambda c: c((fst if left else snd) if a in j else D, u))

    def reader(w, *vs):
        ops = ([w] if a == 0 else []) + [
            lam([o], lambda z: v(z, b) if left else v(b, z))
            for v, j in zip(vs, family) if a in j]
        return g(lam([o], lambda z: compose(ops, z)))
    return [alloc(j) for j in family]+[lam([S]+[P]*len(family), reader)]


def code(n):
    d = n.bit_length()
    m = d+3
    tags = tuple(islice(permutations(range(1, m), d), n))
    assert len(set(tags)) == n
    return m, tags


def data(m, tag):
    return min(set(range(1, m))-set(tag))


def pack(ys, r):
    """The callbacks given to the open reader bind ordinary ground inputs."""
    m, tags = code(len(ys))

    def body(c):
        def read(i, *vs):
            bits = [snd if i & (1 << k) else fst for k in reversed(range(m-3))]
            return c(snd, *bits, *(const(v) for v in vs), *([D]*(2-len(vs))))

        def branch(v):
            fields = [D]*m
            for i in v:
                fields[i] = snd
            if not v:
                fields[0] = const(r(lam([o], lambda x: read(0, x)),
                                    *[lam([o, o], lambda x, y: read(i, x, y))
                                      for i in range(1, len(ys)+1)]))
            if len(v) == m-3:
                def complete(f, w):
                    row = fields.copy()
                    row[data(m, v)] = f
                    row[0] = lam([o, o], lambda x, y: w(x))
                    return c(*row)
                return ys[tags.index(v)](lam([P, S], complete))
            for i in sorted({s[len(v)] for s in tags if s[:len(v)] == v}):
                fields[i] = const(branch(v+(i,)))
            return c(*fields)
        return branch(())
    return lam([arrow(*([P]*m), o)], body)


def direct(n, local=(), switch=False):
    """Allow some labels only in their own V. Such a binder is not shared."""
    rty = arrow(S, *([P]*n), o)
    def build(*args):
        ys, r = args[:-1], args[-1]
        def call(i, fs, ws):
            if i == n:
                vs = [f if f is not None else lam([o, o], lambda x, y:
                      ys[j](lam([P, S], lambda a, w: a(x, y))))
                      for j, f in enumerate(fs)]
                if switch:
                    vs[0], vs[1] = vs[1], vs[0]
                return r(lam([o], lambda x: compose(ws, x)), *vs)
            if i in local:
                return call(i+1, fs+[None], ws)
            return ys[i](lam([P, S], lambda f, w: call(i+1, fs+[f], ws+[w])))
        return call(0, [], [])
    return lam([Y]*n+[rty], build)


def answer(n, local=(), switch=False):
    m, tags = code(n)
    u = arrow(arrow(*([P]*m), o), o)
    def program(y, spare):
        def alloc(tag):
            def run(c):
                def body(*args):
                    f = args[data(m, tag)]
                    x = c(f, lam([o], lambda z: args[0](z, spare)))
                    for i in reversed(tag):
                        x = args[i](spare, x)
                    return x
                return y(lam([P]*m, body))
            return lam([C], run)

        def reader(w, *vs):
            def body(*args):
                def go(k, i):
                    if k == m-2:
                        a = args[-2](spare, spare)
                        if i == 0:
                            return w(a)
                        if i <= n:
                            return vs[i-1](a, args[-1](spare, spare))
                        return spare
                    return args[k](go(k+1, 2*i), go(k+1, 2*i+1))
                return args[0](spare, go(1, 0))
            return y(lam([P]*m, body))
        return direct(n, local, switch)(*[alloc(v) for v in tags],
                                        lam([S]+[P]*n, reader))
    return lam([u, o], program)


def replay(t, size=None, combined=True):
    family = labels(t)[:size]
    n = len(family)
    m, tags = code(n)
    rty = arrow(S, *([P]*n), o)
    assert 4 <= n and m <= 10
    assert (size is not None or n+1 == comb(t, (t+1)//2)-int(t % 2 == 0))
    tests = [supplied(t, family, i) for i in range(t+1)]
    us = [pack(a[:-1], a[-1]) for a in tests]
    for u in us:
        validate(u, {b, g})
        assert order(u.ty) == 4

    def go(local, switch=False):
        a = answer(n, local, switch)
        plain = direct(n, local, switch)
        validate(a, set())
        validate(plain, set())
        assert order(a.ty) == order(plain.ty) == 5
        assert cost(a) == n-len(local)+1+int(bool(local))
        if n <= 20:
            dec = lam([Y]*n+[rty, o], lambda *args:
                      a(replace(pack(args[:-2], args[-2]),
                          {b: args[-1]}), args[-1]))
            ref = lam([Y]*n+[rty, o], lambda *args: plain(*args[:-1]))
            validate(dec, set())
            assert normal(dec) == normal(ref)

        def hits(v):
            term = lam([o, G], lambda z, h: replace(v, {b: z, g: h}))
            return iterative(term, limit=6_000_000)
        failed = set()
        for i, (args, u) in enumerate(zip(tests, us)):
            direct_hit = hits(plain(*args))
            assert hits(a(u, b)) == direct_hit
            if not direct_hit:
                failed.add(i)
        if not switch:
            assert failed == ({t} if local else set()), failed
        else:
            assert failed == set(family[0]) ^ set(family[1]), failed
        return a

    print('tests', t+1, 'slots', m, 'labels', n, 'cost', n+1)
    good = go(())
    all_inside = go(range(n))
    swapped = go((), True)
    variants = range(n) if n <= 20 else (0, n//2, n-1)
    for i in variants:
        go((i,))
    print('wrong labels, all internal and', len(variants), 'single internal choices rejected')
    if combined:
        equation_check(us, good, all_inside, n+1,
                       extra_controls=(swapped,), product_limit=8_000_000)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    replay(5, 4)
    for count in (5, 6, 7):
        replay(count)
    assert [len(labels(t))+1 for t in range(5, 12)] == [
        10, 19, 35, 69, 126, 251, 462]
