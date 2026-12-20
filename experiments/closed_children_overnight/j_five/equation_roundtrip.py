"""Section 23.4. Typed controls for the equation interface.

Python 3.9+, standard library, ../check.py. Run without -O. No inference
of a negative answer from a finite witness sweep.
"""
from itertools import product

from basis_five import A, LABELS, Q, Y, request, support, term, words
from bounded_returns import (G, I, K, S, Term, arrow, b, g, inhabit, lam,
                             normal, o, order, p, validate)
from lists_prepare import replace
from replay import J


def equal(t, u, ctx):
    def close(r):
        return lam([x.ty for x in ctx], lambda *xs: replace(r, dict(zip(ctx, xs))))
    return normal(close(t)) == normal(close(u))


def times(t, u):
    return lam([G], lambda h: t(lam([S], lambda a: u(lam([S],
               lambda c: h(lam([o], lambda v: a(c(v)))))))))


def factor(x, row, erase=True):
    w, args = row

    def body(h):
        loss = h(K(h(I)))
        env = {b: loss}
        if w:
            env[p] = h(I)
        env[g] = lam([S], lambda _: loss) if w and erase else h
        return x(*(replace(a, env) for a in args))
    out = lam([G], body)
    validate(out, {x})
    assert out.ty == J.ty
    return out


def equation(x, rows):
    if not rows:
        return lam([x.ty], lambda _: J)(x)
    out = factor(x, rows[0])
    for row in rows[1:]:
        out = times(out, factor(x, row))
    return out


def check(x, v, ctx, rows, expected):
    t = equation(x, rows)
    validate(t, {x})
    result = replace(t, {x: v})
    assert equal(result, J, ctx) == expected
    return int(expected)


def factors():
    x = Term(A, 'var')
    assert (order(A), order(J.ty)) == (5, 4)
    count = yes = 0
    for d in range(1, 6):
        for word in words(d, True):
            v = term(word)
            ctx = (b,) if word[-1] == 'b' else ()
            s = support(word)
            for k in LABELS:
                yes += check(x, v, ctx, [request(k)], k in s)
                count += 1
    # Use a rigid ground head, a functional head and an extra atom.
    r = Term(o, 'var')
    f = Term(S, 'var')
    a = Term('alpha', 'var')
    h = Term(arrow('alpha', o), 'var')
    ctx = (r, f, a, h)
    ambient = [lam([Y, o], lambda y, z: y(lam([S], lambda u: u(f(z))))),
               lam([Y, o], lambda y, z: y(lam([S], lambda u: h(a)))),
               lam([Y, o], lambda y, z: f(y(lam([S], lambda u: u(r)))))]
    collapsed = {r: b, f: K(b), h: lam(['alpha'], lambda _: b)}
    pairs = 0
    for v in ambient:
        bits = {}
        for k in LABELS:
            w, args = request(k)
            raw = v(*args)
            goal = p if w else g(I)
            hit = equal(raw, goal, ctx+(b, g, p))
            assert equal(replace(raw, collapsed), goal, (a, b, g, p)) == hit
            bits[k] = hit
        for i, j in product(LABELS, repeat=2):
            check(x, v, ctx, [request(i), request(j)], bits[i] and bits[j])
            pairs += 1
    # A physical occurrence at both tests matters, including an inside
    # supplying the old g. Also exercise rigid heads under the fresh binder.
    y = Term(S, 'var')
    bad = (1, (g(I),))
    assert equal(replace(factor(y, bad, False), {y: I}), J, ())
    check(y, I, (), [bad], False)
    for v in (I, K(b), f):
        for left, right in product(((0, (b,)), (0, (g(I),)), bad, (1, (p,))), repeat=2):
            ok = v is I and left[1][0] is not b and right[1][0] is not b
            check(y, v, (b, f), [left, right], ok and left != bad and right != bad)
    for ty in (o, S, A):
        z = Term(ty, 'var')
        pure = inhabit(ty)
        assert (pure is None) == (ty == o)
        check(z, pure or b, () if pure else (b,), [], True)
    # The product preserves a vector of choices even with one dummy equation.
    for w in [('z',), ('y', 'z'), Q]:
        t = equation(x, [request(k) for k in LABELS if k in support(w)])
        for u in [('z',), ('y', 'z'), Q]:
            for v in (I, K(b)):
                e = times(t, equation(y, [(1, (p,))]))
                assert equal(replace(e, {x: term(u), y: v}), J, (b,)) == (u == w and v is I)
    print('single factors', count, 'hits', yes, 'ordered open products', pairs)


def observer_heads():
    # Check independent heavy duplication under the two observers. Some
    # factors are rigid at the root, others at the child, some use h twice.
    r, f = Term(o, 'var'), Term(S, 'var')
    ctx = (r, f)
    trials = [J, lam([G], lambda h: r), lam([G], lambda h: h(f)),
              lam([G], lambda h: f(h(I))), lam([G], lambda h: h(K(h(I)))),
              lam([G], lambda h: h(lam([o], lambda v: h(K(v)))))]
    for a, c, d in product(trials, repeat=3):
        ok = all(equal(t, J, ctx) for t in (a, c, d))
        for t in (times(times(a, c), d), times(a, times(c, d))):
            assert equal(t, J, ctx) == ok
    print('parenthesized triples', 2*len(trials)**3)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    factors()
    observer_heads()
