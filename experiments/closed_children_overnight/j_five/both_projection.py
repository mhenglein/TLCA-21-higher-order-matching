"""Section 23.3. Direct projection endings and two limits. Python 3.9+.

Rows and arms are typed lambda terms. The main grid checks the local
expansion (E) at both levels. The final two losses concern a proposed
rewrite, not a claim that the corresponding lists need more than six.
"""
from itertools import product

from bounded_returns import I, P, arrow, b, g, lam, o, order, p, validate
from lists_prepare import check, row
from prefix_three import L, R
from support import exact
from uniform import const

A = arrow(P, o)
GATE = arrow(A, A, o)
C = arrow(P, P, o)
PROJ = (L, R)
HIT = g(I)


def observe(t, level):
    r = exact(row(t, level))
    check(t, level, r)
    return r


def arms(level):
    truth = p if level else HIT
    yield lam([P], lambda _: b)
    yield lam([P], lambda _: truth)
    for a, c in product((b, truth), repeat=2):
        yield lam([P], lambda t: t(a, c))
    if not level:
        for a, c in ((0, 1), (1, 0), (1, 1)):
            yield lam([P], lambda t: g(lam([o], lambda z:
                                            t(z if a else b, z if c else b))))


def gate(d, i, form, n=0):
    def body(*pair):
        a, f = pair[d], pair[1-d]
        if form == 'direct':
            return a(PROJ[i])
        if form == 'repeat':
            return a(const(a(PROJ[i])))
        if form == 'other':
            return a(const(f(PROJ[i])))
        if form == 'twice':
            return a(const(f(const(f(PROJ[i])))))
        assert form in ('save', 'cross') and n > 0

        def capture(*z):
            t = z[i]
            for _ in range(n):
                t = (a if form == 'save' else f)(const(t))
            return t

        return a(lam([o, o], capture))
    h = lam([A, A], body)
    validate(h, set())
    assert h.ty == GATE and order(h.ty) == 4
    return h


def residual(h, d, f, l, r):
    first = lam([P], lambda t: t(l, r))
    return h(f, first) if d else h(first, f)


def run_grid(level):
    sample = list(arms(level))
    inputs = (const(b), const(p if level else HIT), L, R)
    profiles = {tuple(observe(h(t), level) for t in inputs) for h in sample}
    assert len(profiles) == len(sample) == (6 if level else 9)
    tests = gains = saves = 0
    for d, i in product(range(2), repeat=2):
        direct, repeat, other = [gate(d, i, label) for label in ('direct', 'repeat', 'other')]
        saved = [gate(d, i, 'save', n) for n in (1, 2, 5)]
        for pair in product(sample, repeat=2):
            a, f = pair[d], pair[1-d]
            old = observe(repeat(*pair), level)
            for s in saved:
                assert observe(s(*pair), level) == old
                saves += 1
            for h in (direct, repeat, other):
                x = observe(h(*pair), level)
                y = observe(a(lam([o, o], lambda l, r: residual(h, d, f, l, r))), level)
                assert x <= y and (x == y or h is repeat)
                gains += int(y and not x)
                tests += 1
    print('level', level, 'arms', len(sample), 'expansions', tests, 'strict', gains,
          'same-direction saves', saves)
    return tests, gains, saves


def request(first, second):
    def supply(c):
        l, r = [lam([P], lambda t: c(proj, t)) for proj in PROJ]
        v, w = [lam([P], lambda t: c(t, proj)) for proj in PROJ]
        return c(const(first(l, r)), const(second(v, w)))
    u = lam([C], supply)
    validate(u, {b, g})
    assert order(u.ty) == 4
    return u


def via(y, side, l, r):
    def turn(x, z):
        return x(l(z), r(z))
    return y(lam([P, P], lambda x, z: turn(z, x) if side else turn(x, z)))


def limits():
    # Both controls implement all the residual calls by the actual Y.
    # A bare omega in the first control comes from the second orientation.
    read = lam([P], lambda t: t(b, b))

    def answer(y, n, rewrite):
        def v(f, l=b):
            return via(y, 0, lam([P], lambda t: t(l, b)), f)
        if n == 0:
            hit = via(y, 1, read, read)
            return v(lam([P], lambda t: read(t) if rewrite else v(read, hit)))

        def outer(t):
            def guarded(z):
                use = lam([P], lambda s: s(z(b, b), b))
                return use(t) if rewrite else v(use)
            return via(y, 1, lam([P], guarded), read)
        return v(lam([P], outer))

    cases = ((gate(0, 0, 'cross', 1), lam([A, A], lambda l, r: HIT)),
             (gate(0, 0, 'twice'), lam([A, A], lambda l, r:
                                       g(lam([o], lambda z: l(const(z)))))))
    for n, (first, second) in enumerate(cases):
        u = request(first, second)
        for rewrite in (False, True):
            body = lam([u.ty], lambda y: answer(y, n, rewrite))
            validate(body, {b})
            assert order(body.ty) == 5
            check(body(u), 0, not rewrite)
    print('two losses under the proposed broader elimination, each via a typed Y')


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    assert run_grid(0) == (972, 72, 972)
    assert run_grid(1) == (432, 0, 432)
    limits()


if __name__ == '__main__':
    main()
