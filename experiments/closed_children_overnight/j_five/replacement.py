"""Two-supply obstruction and replacement from replacement.md."""
from itertools import product
from rows import (G, P, S, C, Y, K, I, ROW, arrow, order, lam, o, left, right,
                  tables, read, check_row, normal, callback, at)


def verdict(t):
    result = normal(t) == normal(ROW)
    check_row(t, result)
    return result


def B(q):
    return lam([C], lambda c: c(left, lam([o], lambda z: c(q, K(z)))))


def Z(b):
    return lam([C], lambda c: c(K(K(b)), I))


def probe(y):
    return lam([o, o], lambda x, w: y(lam([P, S], lambda f, v: f(v(x), w))))


def replacement():
    count = 0
    for j in range(3):
        pairs = 0
        for level, values in zip((1, 0), tables()):
            for u in values.values():
                def body(b, g, p):
                    q = [K(K(b)), left, right][j]
                    y = B(q)
                    return (B(probe(y)) if rebuilt else y)(callback(u, b, g, p))
                seen = []
                for rebuilt in (False, True):
                    seen.append(verdict(read(body, level)))
                assert seen[0] == seen[1]
                count += 1
                pairs += seen[0]
        print('D L R'.split()[j], pairs, 'hits on 69 trials')
    return count


def obstruction():
    for t, u in tables()[0].items():
        def body(b, g, p):
            return (Z(b) if first else B(right))(callback(u, b, g, p))
        seen = []
        for first in (True, False):
            seen.append(verdict(read(body, 1)))
        assert not seen[0] or seen[1]
        assert seen[0] == bool(t & at(0, 2))

    def c(j, b, g):
        return lam([P, S], lambda f, v:
                   g(v) if j == 0 else
                   g(lam([o], lambda x: f(x, b))) if j == 1 else
                   f(v(b), g(I)))

    w = lam([Y, C], lambda y, d: y(d))
    assert order(w.ty) == 5
    for j in range(3):
        def body(b, g, p):
            return w(Z(b) if j == 0 else B(right), c(j, b, g))
        check_row(read(body, 0), True)
        check_row(read(lambda b, g, p: c(j, b, g)(left, I), 0), j < 2)


def profiles(extra_gate):
    # Each open answer is green (-1), failure (0), or a free ground
    # variable (positive). Three variables suffice for three outputs.
    # Supply temporary new variables 4,5 in F and 4 in V.
    green = -1
    out = {(j, j, j) for j in range(4)}

    def extend(k):
        result = set()
        for row in out:
            names = sorted({x for x in row if x > 0})
            for locations in product(range(1, 4 + k), repeat=len(names)):
                m = dict(zip(names, locations))
                result.add(tuple(m.get(x, x) for x in row))
        return result

    while True:
        prev = list(out)
        binary, unary = extend(2), extend(1)
        for row in prev:
            # Every usable ordinary probe selects the same arm on
            # a suffix of the three rows and fails on the rest.
            for j in (1, 2):
                out.add((0,)*j + row[j:])
            if extra_gate:
                # Deliberately illegitimate first vs second selection
                # on the last two rows. It should admit an answer.
                for other in prev:
                    out.add((0, row[1], other[2]))
        for f in binary:
            for v in unary:
                v_b = 0 if v[2] == 4 else v[2]
                f_out = {4: v_b, 5: green}.get(f[2], f[2])
                out.add((green if v[0] == 4 else 0,
                         green if f[1] == 4 else 0, f_out))
        if len(prev) == len(out):
            assert ((green,)*3 in out) == extra_gate
            print('closure', len(out), 'profiles, extra gate', extra_gate)
            return


def diagonal():
    for level in (0, 1):
        for merge in (False, True):
            def body(b, g, p):
                def fml(y, pin, z):
                    def t(f, h, w):
                        return f(h(w(z), pin), z)
                    return y(lam([P, S], lambda f, v:
                             t(f, f, v) if merge else
                             y(lam([P, S], lambda h, w: t(f, h, w)))))
                w = lam([Y, o, o], fml)
                assert order(w.ty) == 5
                return w(B(right), p if level else g(I), b)
            check_row(read(body, level), not merge)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    count = replacement()
    obstruction()
    profiles(False)
    profiles(True)
    diagonal()
    print('PASS:', count, 'replacement pairs, 24 inside comparisons, 6 trial and 4 diagonal controls')
