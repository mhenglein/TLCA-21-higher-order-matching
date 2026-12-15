"""Two-label checks for the state-path argument (Python 3.9+, run with -B).

Tests C1, C4 and C5 specialize Tsukada v1, pp. 23-26, to singleton
sets A = S = {alpha}, C = {beta}. The draft's adapters are explicit.
Use the original term builders and normalizer and a separate, strict
three-colour interpretation of the resulting terms.
"""
from check import (A, C, D, G, I, K, S, X, arrow, lam, normal, o, order,
                   pack, rows, tail, target, witness)


X2 = arrow(D, A, A, C, o)


def value(t):
    """No head reduction or quotation. Evaluate typed functions directly."""
    fuel = 200_000

    def blank(ty):
        if isinstance(ty, tuple):
            return lambda _: blank(ty[1])
        return 0

    def ev(u, env):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise RuntimeError("colour check budget exceeded")
        if u.head == 'var':
            return env[u]
        if u.head == 'lam':
            x, body = u.args
            return lambda z: ev(body, {**env, x: z})
        if u.head == 'app':
            f, x = u.args
            return ev(f, env)(ev(x, env))
        if u.head in ('token', 'rigid'):
            return blank(u.ty)
        raise ValueError(u.head)

    return ev(t, {})


goal = normal(lam([o, G], lambda b, g: g(I)))


def row_ok(t):
    b = value(t)(0)(lambda f: int(f(2) == 2))
    assert b == (normal(t) == goal)
    return bool(b)


def packed_ok(seq):
    t = pack(seq)
    b = value(t)(lambda f: lambda h: int(f(2)(0) == 2 and h(0)(2) == 2))
    assert b == (normal(t) == normal(target))
    return bool(b)


def candidate(keep, reverse=False, swap_visit=False):
    """Pure terms. Use keep=None for an honest control."""
    def body(d, alpha, beta, r):
        def flip(k):
            return lam([S]*3, lambda p, q, u: k(u, q, p))

        def first(s, *f):
            def second(t, *v):
                def word(i):
                    a, b = f[i], v[i]
                    if swap_visit and i in (1, 2):  # V and U only
                        a, b = b, a
                    return lam([o], lambda x: a(b(x)))

                words = [word(i) for i in range(4)]
                if keep is None:
                    end = t
                elif keep == 1:
                    end = flip(t)
                else:
                    end = lam([S]*3, lambda *p: t(K(d(*p)), p[1], K(d(*p))))
                return r(end, *words)
            return beta(s, lam([D] + [S]*4, second))

        if reverse:
            alpha, beta = beta, alpha
        if keep is None:
            start = d
        elif keep == 1:
            start = flip(d)
        else:
            start = lam([S]*3, lambda *p: p[keep](d(I, I, I)))
        return alpha(start, lam([D] + [S]*4, first))
    return lam([D, A, A, C], body)


def atom(x, name):
    """One old pass-through query on the lifted two-label candidate x."""
    def row(b, g):
        def leaf(y):
            def enc(t):
                return lam([S]*3, lambda *p: t(*(u(b) for u in p)))

            def dec(k):
                return lam([o]*3, lambda *p: k(*(K(u) for u in p)))

            def fields(alpha, k, cb):
                if name == 'first':
                    return I, K(y if alpha else b), I, I

                def enter(i, *fs):
                    switch = lam([o]*3, lambda *p: k(*([p[i]]*3)))
                    return cb(enc(switch), *fs)

                if alpha:
                    enter_one = lam([o], lambda u: enter(
                        1, I, I, K(u if name == 'exists' else b), K(u)))
                    wall = lam([o], lambda u: k(
                        u, b if name == 'exists' else enter(0, I, I, I, I), u))
                    return enter_one, wall, I, I
                mark = lam([o], lambda u: k(u, enter(2, I, I, K(u), I), u))
                return I, mark, I, I

            def allocator(alpha):
                return lam([D, C], lambda k, cb: cb(k, *fields(alpha, dec(k), cb)))

            def read(k, O, V, U, R):
                if name == 'first':
                    return V(b)
                return dec(k)(R(O(y)), V(b if name == 'exists' else R(b)), U(b))

            root = enc(lam([o]*3, lambda u, v, w: u))
            return x(root, allocator(True), allocator(False), lam([D] + [S]*4, read))

        return g(lam([o], leaf))
    return lam([o, G], row)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert order(X2) == 6 and order(target.ty) == 4
    cal, structural = rows(), tail()
    wraps = {f'wrap{i}' for i in range(3)}
    # All 25 of these tests use the same allocator at both labels.
    cases = [
        ('AB', None, False, False, {'empty'}),
        ('BA', None, True, False, {'first', 'exists'}),
        ('BA visiting AB', None, True, True, {'exists'}),
        *((f'X{i}', i, False, False, wraps - {f'wrap{i}'}) for i in range(3)),
    ]
    subsets = [set(), *({i} for i in wraps), *(wraps - {i} for i in wraps), wraps]
    assert len(set(map(frozenset, subsets))) == 8
    for label, keep, reverse, swap_visit, want in cases:
        x = candidate(keep, reverse, swap_visit)
        assert x.ty == X2
        both = lam([D, A, C], lambda d, a, r: x(d, a, a, r))
        assert both.ty == X
        tests = {k: u(both) for k, u in {**cal, **structural}.items()}
        tests.update({k: atom(x, k) for k in ('first', 'exists', 'empty')})
        assert len(tests) == 28
        fail = {k for k, u in tests.items() if not row_ok(u)}
        print(label, 'failed', sorted(fail))
        assert fail == want
        for selected in subsets:
            seq = {k: t for k, t in tests.items() if k not in wraps or k in selected}
            assert packed_ok(list(seq.values())) == (
                keep is not None and selected <= {f'wrap{keep}'})
            # Each gap atom alone is feasible with First. Witness both cases.
            if keep is None and len(want) == 1:
                assert packed_ok([t for k, t in seq.items() if k not in want])

    for mode, bad in [('skip', {'cover'}), ('twice', {'depth0', 'depth1', 'depth2'}),
                      ('hidden', set()), ('captured', {'return0', 'return1', 'return2'}),
                      ('repeat', set()), ('rigid', {'cover', 'ring0', 'ring3', 'scrub',
                                                      'word0', 'wrap0', 'wrap1', 'wrap2'})]:
        ts = {k: t(witness(mode)) for k, t in cal.items()}
        assert {k for k, t in ts.items() if not row_ok(t)} == bad
        # Two short packs keep the strict evaluator's call depth bounded
        # even for the captured and hidden-reader controls.
        for half in (list(ts)[:10], list(ts)[10:]):
            assert packed_ok([ts[k] for k in half]) == bad.isdisjoint(half)
    print('PASS: 288 row checks and 76 packed checks with both evaluators')


if __name__ == '__main__':
    main()
