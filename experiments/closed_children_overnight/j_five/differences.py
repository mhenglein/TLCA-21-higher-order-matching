"""Small checks and periodic-tail decision functions for differences.md.

Fixed grids on actual terms use the argument enumeration of unbounded.md.
Caps and normalizer limits raise exceptions, never a negative verdict.
"""
from itertools import product
from math import gcd
from _powers import a, c, columns, domains, power
from _three import pure
from _unbounded import argument_trees, data, realize
from adjacent import C, counts, num, read, repeat, supplied
from replay import I, K, S, lam, o, order


def common(f, g, cap=25000):
    """Return the divisor, number of probes and direct example for each gap."""
    if not __debug__:
        raise RuntimeError('run without -O')
    assert f.ty == g.ty and order(f.ty) <= 4 and pure(f) and pure(g)
    h, u = data(f)
    k, v = data(g)
    degree = max(h, k)
    assert degree >= 1
    choices = []
    for i, (ty, rs) in enumerate(zip(domains(f.ty), columns(f.ty))):
        if i not in u | v:
            choices.append([lam(domains(ty), lambda *xs: a)])
        else:
            # argument_trees uses range(bound+2), here 0..degree.
            ts = argument_trees(rs, degree-1, cap)
            choices.append([lam(domains(ty), lambda *xs: realize(t, xs)) for t in ts])
    d = seen = 0
    hits = {}
    for args in product(*choices):
        seen += 1
        if seen > cap:
            raise RuntimeError('grid budget exceeded')
        delta = read(g(*args))-read(f(*args))
        d = gcd(d, delta)
        hits.setdefault(delta, args)
    return d, seen, hits


# A tail description is (period, cutoff, positive residues on magnitudes,
# negative residues on magnitudes, exceptions at magnitudes <= cutoff).
def hits(spec, d):
    p, cutoff, pos, neg, small = spec
    assert d > 0 and p > 0 and cutoff >= 0
    assert all(0 <= r < p for r in pos | neg)
    assert all(abs(x) <= cutoff for x in small)
    return (any(r % gcd(d, p) == 0 for r in pos),
            any(r % gcd(d, p) == 0 for r in neg),
            any(x % d == 0 for x in small))


def classify(spec):
    """None means decidable. Otherwise return a divisor and a bounded sign."""
    p, cutoff, pos, neg, small = spec
    if 0 in small:
        return None
    for w in [p, *map(abs, small)]:
        for d in range(1, w+1):
            if w % d:
                continue
            u, v, e = hits(spec, d)
            if (u or v or e) and not (u and v):
                return d, (-1 if u else 1)
    return None


def decide(f, g, spec, cap=25000):
    if classify(spec) is not None:
        raise ValueError('outside the decidable tail class')
    if 0 in spec[4]:
        return True
    d = common(f, g, cap)[0]
    return d != 0 and any(hits(spec, d))


def example(d):
    # section 4, padded by an ignored Church input to give order four
    return tuple(lam([C, S, S, o], lambda _, f, g, x:
                 f(g(repeat((f, g)[j], d, x)))) for j in (0, 1))


def typed_grids():
    all_other = (1, 0, {0}, {0}, set())
    one_mod_four = (4, 0, {1}, {3}, set())
    odd_exception = (4, 1, {1}, {1}, {-1})
    count = large = 0
    for d in range(1, 6):
        f, g = example(d)
        value, probes, found = common(f, g)
        assert value == d and {-d, 0, d} <= set(found)
        assert decide(f, g, one_mod_four) == bool(d % 2)
        assert decide(g, f, odd_exception) == bool(d % 2)
        assert decide(f, g, all_other)
        assert not decide(f, f, all_other)
        count += probes
        # Nested calls using the input again to construct two unary steps.
        for i, j in product(range(4), repeat=2):
            def body(y):
                u = lam([o], lambda z: power(i, z))
                v = lam([o], lambda z: power(j, z))
                h = lam([o], lambda z: y(num(i), u, v, z))
                return y(num(j), h, K(c(a)) if not j else u, a)
            t = lam([f.ty], body)
            assert order(t.ty) == 5
            assert (read(t(g))-read(t(f))) % d == 0
            large += 1
    # Coefficients of k^2-k have gcd one. Its values have gcd two.
    f = lam([C, S, o], lambda n, s, x: s(n(I, n(n(I), n(s, x)))))
    g = lam([C, S, o], lambda n, s, x: s(n(I, n(n(s), n(I, x)))))
    d, probes, found = common(f, g, cap=35000)
    assert d == 2 and 2 in found and all(v >= 0 for v in found)
    for k, t in product(range(8), range(4)):
        l, r = counts((f, g), [supplied(1, k, True)], lam([o], lambda z: power(t, z)), a)
        assert r-l == t*k*(k-1)
    assert classify((1, 0, {0}, set(), set())) is not None
    try:
        common(f, g, cap=1)
        raise AssertionError('expected a limit')
    except RuntimeError:
        pass
    return count+probes, large


def polynomial_pair(b, sign, d, m, r):
    # b + sign*d*(5*(m*k-r)^2 + t). Numeric parameters k,t.
    e = sign*d
    blocks = (((), b+5*e*r*r), ((0,), -10*e*m*r),
              ((0, 0), 5*e*m*m), ((1,), e))

    def make(side):
        def body(n, z, f, seed):
            res = seed
            for indexes, coeff in reversed(blocks):
                h = lam([o], lambda u: repeat(f, max(0, side*coeff), u))
                for j in reversed(indexes):
                    h = (n, z)[j](h)
                res = h(res)
            return f(n(I, z(I, res)))
        return lam([C, C, S, o], body)
    return make(-1), make(1)


def reductions():
    total = 0
    for (m, r), sign, b in product(((1, 2), (2, 1)), (1, -1), (2, -2)):
        pair = polynomial_pair(b, sign, 2, m, r)
        assert all(order(f.ty) == 4 and pure(f) for f in pair)
        gaps = []
        for k, t, w, drop in product(range(4), range(2), (0, 1, 2, None), (None, 0, 1)):
            steps = [supplied(1, k, drop != 0), supplied(2, t, drop != 1)]
            step = K(a) if w is None else lam([o], lambda x: power(w, x))
            l1, l2 = counts(pair, steps, step, a)
            delta = l2-l1
            gaps.append(delta)
            if w is None or drop is not None:
                assert delta == 0
            else:
                assert delta == w*(b+sign*2*(5*(m*k-r)**2 + t))
            total += 1
        assert gcd(*gaps) == 2
        if m == 1:
            assert b in gaps
        else:
            assert all(not v or sign*v > 2 for v in gaps)
    return total


def tails():
    # Independently check periodic membership by testing consecutive
    # multiples, long enough for the full cycle d*n mod p.
    total = 0
    for p in range(1, 5):
        sets = [{j for j in range(p) if i >> j & 1} for i in range(1 << p)]
        for pos, neg, small in product(sets, sets, (set(), {-1}, {2, -3}, {0})):
            spec = p, 3, pos, neg, small
            ok = True
            for d in range(1, 2*p+5):
                tail = [any(i*d % p in side for i in range(4, 4+p)) for side in (pos, neg)]
                finite = any(i*d in small for i in range(-3, 4))
                assert hits(spec, d) == (*tail, finite)
                ok &= not (finite or any(tail)) or all(tail)
            reason = classify(spec)
            assert (reason is None) == (ok or 0 in small)
            if reason:
                d, sign = reason
                value = hits(spec, d)
                assert any(value) and not value[0 if sign > 0 else 1]
            total += 1
    return total


def composed():
    # Each observer is pure. Its result for either input is applied
    # to the same step, with the next observer supplying its seed.
    f = lam([S, S, o], lambda u, v, x: u(v(repeat(v, 10, x))))
    g = lam([S, S, o], lambda u, v, x: u(v(repeat(u, 6, x))))
    total = 0
    for i, j in product(range(5), repeat=2):
        def run(y, s, seed):
            for _ in range(i):
                seed = y(s, I, seed)
            for _ in range(j):
                seed = y(I, s, seed)
            return seed
        z = lam([f.ty, S, o], run)
        assert pure(z) and read(z(g, c, a))-read(z(f, c, a)) == 6*i-10*j
        total += 1
    assert common(f, g)[0] == 2
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    probes, nested = typed_grids()
    print(f'PASS {probes} grid evaluations, {nested} nested inputs, '
          f'{tails()} periodic descriptions, {reductions()} signed tests, {composed()} sums')
