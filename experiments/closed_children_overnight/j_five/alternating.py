"""Checks for alternating.md. Local checks, Python 3.9+, no external packages."""
from itertools import product

from replay import I, K, S, arrow, lam, o, order
from rows import C, P, left, read, right
from support import check_row


Y0 = arrow(C, o)
Y = arrow(C, P, o)
END = arrow(P, S, S, S, o)
TYPES = [Y0, Y, Y, END, o]


def data(i, b, g, p):
    z, m = K(b), K(K(b))

    def root(c):
        return (c(left, I), c(right, z), c(m, K(c(left, I))), c(left, z))[i]

    def step(parity):
        def head(c, d):
            # A,B and then the unary-first and branch-first cases.
            if i == 0:
                return c(left, lam([o], lambda a: d(a, b)))
            if i == 1:
                return c(lam([o, o], lambda l, r: d(b, r)), z)
            if i == 2+parity:
                return c(m, K(d(c(left, I), b)))
            return c(lam([o, o], lambda l, r:
                         c(left, lam([o], lambda a: d(a, b)))), z)
        return lam([C, P], head)

    def end(f, u, a, d):
        return (g(lam([o], lambda l: u(a(f(l, b))))),
                g(lam([o], lambda l: f(b, l))),
                u(f(a(p), b)),
                f(d(p), b))[i]
    return lam([C], root), step(0), step(1), lam([P, S, S, S], end), b


def words(n):
    assert n >= 0 and n % 2 == 0
    return tuple(tuple(j+k for j in range(n-2, -1, -2) for k in (s, s+1))
                 for s in (0, 1))


def body(n, choices):
    paths = words(n)

    def implement(start, even, odd, end, b):
        def loop(i, fields):
            f, u = fields[-1]
            if i == n:
                def word(js):
                    def scan(a):
                        for j in reversed(js):
                            a = fields[j][1](a)
                        return a
                    return lam([o], scan)
                return end(f, u, *map(word, paths))
            k = choices[i]
            if isinstance(k, int):
                old = fields[k][0]
            elif k == 'nested':
                old = lam([o, o], lambda l, r: f(l, fields[0][0](l, r)))
            elif isinstance(k, tuple):
                # x_j with a unary test u_a on its left arm.
                j, a = k
                old = lam([o, o], lambda l, r: fields[j][0](fields[a][1](l), r))
            else:
                old = {'L': left, 'R': right, 'D': K(K(b))}[k]
            return (even, odd)[(i+1) % 2](
                lam([P, S], lambda a, v: loop(i+1, fields+[(a, v)])), old)
        return start(lam([P, S], lambda f, u: loop(0, [(f, u)])))
    return lam(TYPES, implement)


def check(choices, bits):
    obj = body(len(choices), choices)
    assert obj.ty == arrow(*TYPES, o) and order(obj.ty) == 5
    assert tuple(map(order, TYPES)) == (4, 4, 4, 3, 1)
    for i, bit in enumerate(bits):
        row = read(lambda *args: obj(*data(i, *args)), int(i >= 2))
        check_row(row, bit == '1')
    return len(bits)


def examples():
    count = 0
    for n in range(0, 7, 2):
        count += check(list(range(n)), '1111')
        for i in range(n):
            late = '01' if i % 2 else '10'
            for j in ['L', 'R', 'D', *range(i)]:
                spec = list(range(n))
                spec[i] = j
                if isinstance(j, int):
                    bits = '11' + ('00' if (i-j) % 2 == 0 else late)
                else:
                    bits = dict(L='10' + (late if i else '11'), R='0100', D='0000')[j]
                count += check(spec, bits)
    count += check(['nested']*4, '1111')
    count += check([(i, i) for i in range(4)], '1100')
    count += check([(i, 0) for i in range(4)], '1110')
    count += check([0, 'L', 0, 3], '1100')
    count += check([0, (1, 0), 2, (3, 2)], '1110')
    return count


# Function codes for D, projection, H on the chain D < projection < H.
def val(x, z):
    return (0, z, 1)[x]


def raw(choices, track):
    n = len(choices)
    paths = words(n)

    def go(xs, us):
        i = len(xs)
        if i > n:
            path = paths[track]
            z = 1
            for j in reversed(path):
                z = val(us[j], z)
            z = val(xs[-1], z)
            return z if track else val(us[-1], z)

        def c(x, u):
            return go(xs+(x,), us+(u,))

        if i:
            j = choices[i-1]
            a = xs[j] if isinstance(j, int) else int(j == 'L')
        else:
            a = 0 if track else 1
        if i % 2 == track:
            return c(0, 2*val(a, c(1, 1)))
        if not i:
            return c(1, 0)
        return c(2*c(1, a), 0)
    return go((), ())


def raw_checks():
    count = 0
    for n in (0, 2, 4):
        ok = []
        for seq in product(*[('L', 'R', 'D', *range(i+1)) for i in range(n)]):
            bb = [1]
            for j in seq:
                bb.append(bb[j] if isinstance(j, int) else int(j == 'R'))
            quiet = all(isinstance(j, int) or j == 'L' for j in seq)
            passed = quiet and bb[-1] and raw(seq, 0) and raw(seq, 1)
            if passed:
                ok.append(seq)
            count += 1
        assert ok == [tuple(range(n))]
    return count


def disjoint():
    # Two monotone 3 x 3 tables. Coordinates are D,L,H and D,I,H.
    domain = tuple(product(range(3), repeat=2))
    tabs = []
    for bits in product(range(2), repeat=len(domain)):
        c = dict(zip(domain, bits))
        if all(c[x, u] <= c[2, u] and c[x, u] >= c[0, u] and
               c[x, u] <= c[x, 2] and c[x, u] >= c[x, 0] for x, u in domain):
            tabs.append(c)
    assert len(tabs) == 20
    count = 0
    for a, t in product(tabs, repeat=2):
        if any(a[x, u] and t[2-x, 2-u] for x, u in domain):
            continue
        for u, v in domain:
            if u+v > 2:
                continue
            early = t[0, 2*val(v, t[1, 1])]
            late = t[2*t[1, v], 0]
            assert not (a[1, u] and (early or late))
            assert not (a[1, 1] and (t[1, 0] or t[0, 2*t[1, 1]]))
            count += 1
    return count


def schedules():
    checked = 0
    for n in range(2, 26, 2):
        a, b = words(n)
        assert sorted((n,)+a) == list(range(n+1))
        assert sorted(b) == list(range(1, n+1))
        for r in range(n):
            row = (b if r % 2 else (n,)+a)
            before = set(row[:row.index(r)])
            assert before == set(range(r+2, n+1))
            assert row[row.index(r)+1] == r+1
            checked += 1
    return checked


if __name__ == '__main__':
    print('typed rows', examples())
    print('raw sequences', raw_checks())
    print('disjoint comparisons', disjoint())
    print('positions', schedules())
