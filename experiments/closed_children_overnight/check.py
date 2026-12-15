"""Small typed examples for the draft, Python >=3.9, no dependencies.

One label. The four-channel rows adapt T. Tsukada, Undecidability of
Fifth-Order beta-eta-Matching, v1, sections 2 and 3 (see draft for links).
Construct actual terms, normalize by head reduction with
environments and quote at the declared type. No test for a structural
condition on the candidate is used to decide any equation.
"""
from itertools import count


def arrow(*types):
    result = types[-1]
    for domain in reversed(types[:-1]):
        result = (domain, result)
    return result


def order(t):
    return 1 if isinstance(t, str) else max(1 + order(t[0]), order(t[1]))


class Term:
    def __init__(self, ty, head, *args):
        self.ty, self.head, self.args = ty, head, args

    def __call__(self, *args):
        t = self
        for x in args:
            assert t.ty[0] == x.ty and len(t.ty) == 2, (t.ty, x.ty)
            t = Term(t.ty[1], 'app', t, x)
        return t


def lam(types, body):
    vs = [Term(t, 'var') for t in types]
    result = body(*vs)
    for v in reversed(vs):
        result = Term(arrow(v.ty, result.ty), 'lam', v, result)
    return result


def normal(t):
    """Quote a closed term with levels. Arguments are suspended terms."""
    fuel = count(200_000, -1)

    def quote(ty, term, env, depth):
        args = []
        while isinstance(ty, tuple):
            a, ty = ty
            args.insert(0, (Term(a, depth), {}))
            depth += 1
        while True:
            if next(fuel) <= 0:
                raise RuntimeError("example budget exceeded")
            if term.head == 'app':
                term, x = term.args
                args.append((x, env))
            elif term.head == 'lam':
                v, term = term.args
                env = {**env, v: args.pop()}
            elif term.head == 'var':
                term, env = env[term]
            else:
                return term.head, tuple(quote(x.ty, x, e, depth) for x, e in reversed(args))

    return t.ty, quote(t.ty, t, {}, 0)


o = 'o'
S = arrow(o, o)
D = arrow(S, S, S, o)
C = arrow(D, S, S, S, S, o)
A = arrow(D, C, o)
X = arrow(D, A, C, o)
G = arrow(S, o)
P = arrow(o, o, o)
H = arrow(P, P, o)
I = lam([o], lambda z: z)
fst = lam([o, o], lambda x, y: x)
snd = lam([o, o], lambda x, y: y)
target = lam([H], lambda h: h(fst, snd))


def K(t):
    return lam([o], lambda _: t)


def choose(i, v, off, n=3):
    return tuple(v if j == i else off for j in range(n))


def rows():
    """Each test is a term lambda X b g. body."""
    def tests(x, b, g):
        z = K(b)
        dead = lam([S]*3, lambda *args: b)
        pi = lambda i: lam([S]*3, lambda *ps: ps[i](b))
        delta = lambda i: lam([S]*3, lambda *ps: g(ps[i]))
        e = lambda i, u: choose(i, K(u), z)
        direct = lambda k, cb: cb(k, z, z, z, z)

        def at(d, alloc, read):
            return x(d, lam([D, C], alloc),
                     lam([D] + [S]*4, lambda k, *w: read(k, w)))

        def leaf(alloc, read):
            return g(lam([o], lambda y: at(dead, alloc, lambda k, w: read(y, w))))

        yield 'shape', leaf(lambda k, cb: cb(dead, z, z, z, z), lambda y, w: y)
        yield 'scrub', at(dead, lambda k, cb: cb(dead, I, I, I, I),
                          lambda k, w: g(lam([o], lambda u: w[0](w[1](w[2](w[3](u)))))))
        for i in range(4):
            j = (i+1) % 4
            yield f'word{i}', leaf(lambda k, cb: cb(dead, *choose(i, I, z, 4)),
                                   lambda y, w: w[i](y))

            def ring(k, cb):
                fs = list(choose(j, I, z, 4))
                fs[i] = lam([o], lambda u: cb(dead, *choose(j, K(u), z, 4)))
                return cb(dead, *fs)

            yield f'ring{i}', leaf(ring, lambda y, w: w[j](w[i](y)))
        for i in range(3):
            yield f'return{i}', at(pi(i), direct,
                                    lambda k, w: g(lam([o], lambda u: k(*e(i, u)))))
            yield f'depth{i}', at(delta(i), direct, lambda k, w: k(*choose(i, I, z)))
            yield f'wrap{i}', at(pi(i), lambda k, cb:
                                 cb(k, lam([o], lambda u: k(*e(i, u))), z, z, z),
                                 lambda k, w: g(w[0]))

        def cover(k, cb):
            return cb(k, lam([o], lambda u: cb(pi(1), z, K(u), z, z)), I, z, z)

        yield 'cover', at(pi(0), cover, lambda k, w: k(K(g(w[0])), K(w[1](b)), z))

    x, b, g = [Term(t, 'var') for t in (X, o, G)]
    result = {}
    for label, body in tests(x, b, g):
        for v in (g, b, x):
            body = Term(arrow(v.ty, body.ty), 'lam', v, body)
        result[label] = body
    assert len(result) == 20
    return result


def tail():
    """Tsukada v1, pp. 39–40, with the draft's state and callback adapters."""
    def query(mode, x, b, g):
        def leaf(y):
            enc = lambda t: lam([S]*3, lambda *p: t(*(u(b) for u in p)))
            dec = lambda k: lam([o]*3, lambda *p: k(*(K(u) for u in p)))
            root = enc(lam([o]*3, lambda i, j, l: i))
            switch = lambda t, i: lam([o]*3, lambda *p: t(*([p[i]]*3)))

            def old_slots(t, reenter):
                if mode == 'nonempty':
                    return K(y), I, I, I
                if mode in ('sortO', 'sortR'):
                    j = 0 if mode == 'sortO' else 3
                    f = list(choose(j, lam([o], lambda u: t(u, b, u)), I, 4))
                    f[1] = lam([o], lambda u: reenter(switch(t, 1), *choose(j, K(u), I, 4)))
                    return f
                i, j = (1, 2) if mode == 'syncVU' else (2, 1)
                f = [I]*4

                def enter(u):
                    new = [I]*4
                    new[i], new[j] = K(u), K(b)
                    return reenter(switch(t, 1), *new)

                f[0] = lam([o], enter)
                f[i] = lam([o], lambda u: t(u, reenter(switch(t, 2),
                                                       *choose(j, K(u), I, 4)), u))
                return f

            def alloc(k, cb):
                return cb(k, *old_slots(dec(k), lambda t, *fs: cb(enc(t), *fs)))

            def read(k, *w):
                if mode == 'nonempty':
                    return w[0](b)
                if mode in ('sortO', 'sortR'):
                    return dec(k)(w[1](y), w[0 if mode == 'sortO' else 3](b), b)
                i, j = (1, 2) if mode == 'syncVU' else (2, 1)
                return dec(k)(w[0](y), w[i](b), w[j](b))

            return x(root, lam([D, C], alloc), lam([D] + [S]*4, read))
        return g(lam([o], leaf))
    return {mode: lam([X, o, G], lambda x, b, g: query(mode, x, b, g))
            for mode in ('nonempty', 'sortO', 'sortR', 'syncVU', 'syncUV')}


def pack(terms):
    """Fold each half, then put their two results in different children."""
    def joined(seq, g):
        if len(seq) == 1:
            return seq[0](g)
        return seq[0](lam([S], lambda p: joined(seq[1:],
                      lam([S], lambda q: g(lam([o], lambda u: p(q(u))))))))

    def build(h):
        b = h(K(K(h(fst, snd))), snd)
        seq = [t(b) for t in terms]
        n = len(seq)//2
        return joined(seq[:n], lam([S], lambda p: joined(seq[n:], lam([S], lambda q:
                      h(lam([o, o], lambda u, v: p(u)), lam([o, o], lambda u, v: q(v)))))))

    return lam([H], build)


def witness(kind):
    """Vary a one- or two-site body. All four words use one site by default."""
    def body(d, a, r):
        def swap(k):
            return lam([S]*3, lambda p, q, u: k(q, p, u))

        if kind == 'empty':
            return r(d, I, I, I, I)

        def first(s, *f):
            k = s
            w = list(f)
            if kind == 'captured':
                k = lam([S]*3, lambda *p: r(lam([S]*3, lambda *q: s(*p)), *f))
            if kind == 'hidden':
                # These reader calls survive inside each branch of the long state.
                us = lambda p: lam([o], lambda x: p(r(lam([S]*3, lambda *q: x), *f)))
                k = lam([S]*3, lambda *p: s(*(us(u) for u in p)))
            if kind == 'twice':
                k = lam([S]*3, lambda *p: s(*[lam([o], lambda x: s(*p))]*3))
            if kind == 'repeat':
                w[0] = lam([o], lambda x: f[0](f[0](x)))
                k = lam([S]*3, lambda *p: s(*[lam([o], lambda x: u(u(x))) for u in p]))
            if kind == 'skip':
                k = d
            if kind == 'partial':
                w[1] = I
            if kind == 'inner':
                w[0] = lam([o], lambda x: a(s, lam([D] + [S]*4,
                            lambda t, *u: u[0](f[0](x)))))
            if kind == 'rigid':
                foreign = Term(arrow('extra', o), 'rigid')
                w[0] = K(foreign(Term('extra', 'token')))
            if kind in ('inactive', 'two', 'permuted', 'sort', 'sync', 'reverse'):
                def second(t, *v):
                    if kind == 'inactive':
                        return r(t, *f)
                    ws = [lam([o], lambda x: f[i](v[i](x))) for i in range(4)]
                    reverse = {'sort': [0], 'sync': [1], 'reverse': [1, 2]}
                    for j in reverse.get(kind, []):
                        ws[j] = lam([o], lambda x: v[j](f[j](x)))
                    return r(swap(t) if kind == 'permuted' else t, *ws)
                return a(s, lam([D] + [S]*4, second))
            return r(k, *w)
        return a(swap(d) if kind == 'permuted' else d, lam([D] + [S]*4, first))
    return lam([D, A, C], body)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert [order(t) for t in (S, D, C, A, X, target.ty)] == [2, 3, 4, 5, 6, 4]
    assert normal(target)[1] == (0, ((1, ()), (2, ())))
    assert normal(I) == normal(lam([o], lambda z: I(z)))
    tests = rows()
    expected = normal(lam([o, G], lambda b, g: g(I)))
    cases = {
        'plain': set(), 'two': set(), 'inactive': set(), 'repeat': set(),
        'permuted': {'wrap0', 'wrap1', 'cover'}, 'skip': {'cover'},
        'captured': {'return0', 'return1', 'return2'},
        'twice': {'depth0', 'depth1', 'depth2'},
        'partial': {'ring0', 'cover'}, 'inner': {'ring0', 'cover'},
        'rigid': {'cover', 'ring0', 'ring3', 'scrub', 'word0', 'wrap0', 'wrap1', 'wrap2'},
    }
    for name, required in cases.items():
        x = witness(name)
        terms = {label: t(x) for label, t in tests.items()}
        failed = {label for label, t in terms.items() if normal(t) != expected}
        packed = normal(pack(list(terms.values()))) == normal(target)
        print(name, ','.join(sorted(failed)) or 'all 20 pass', 'packed', packed)
        assert required == failed
        assert packed == (not failed)
    structural = tail()
    for name, want in [('plain', set()), ('two', set()), ('inactive', set()),
                       ('repeat', set()), ('hidden', set()), ('reverse', set()),
                       ('empty', {'nonempty'}), ('sort', {'sortO'}), ('sync', {'syncVU'})]:
        x = witness(name)
        terms = [r(x) for r in tests.values()]
        assert all(normal(u) == expected for u in terms)
        failed = {label for label, t in structural.items() if normal(t(x)) != expected}
        packed = normal(pack(terms + [t(x) for t in structural.values()])) == normal(target)
        print('tail', name, ','.join(sorted(failed)) or 'all 25 pass', 'packed', packed)
        assert failed == want and packed == (not failed)
    good = lam([o, G], lambda b, g: g(I))
    for bad in (lam([o, G], lambda b, g: b),
                lam([o, G], lambda b, g: g(K(g(I)))),
                lam([o, G], lambda b, g: g(K(b)))):
        for i in range(4):
            terms = [good]*4
            terms[i] = bad
            assert normal(pack(terms)) != normal(target)
    print('PASS: 11 calibration cases, 9 with structural tests, 12 placement checks')


if __name__ == '__main__':
    main()
