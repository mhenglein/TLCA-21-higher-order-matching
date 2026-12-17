"""Two orders on each of three lists of old selectors. See mirrors.md."""
from collections import Counter
from itertools import permutations, product

from lost import ROW_A, ROW_C, T, supplies, word
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, Y, left, read, right
from support import check_row

PAIRS = ((0, 1), (0, 2), (1, 2))
E8 = arrow(*([S]*8+[o]))


def tracks(n):
    assert n >= 3
    orders = []
    for t in range(3):
        line = [i for i in range(n) if t in PAIRS[i % 3]]
        orders += [line, line[::-1]]
    return orders


def body(n, style):
    lines = tracks(n)

    def build(s, y, e, b, *old):
        xs, us = old[:n], old[n:]

        def chain(fs):
            return lam([o], lambda z: word(fs, z))

        if style == 'flat':
            units = [lam([o], lambda z: f(z, b)) for f in xs]
            return e(I, I, *(chain([units[i] for i in line]) for line in lines))

        def layers(hs):
            i = len(hs)
            if i == n:
                return e(chain(us), chain(hs),
                         *(chain([hs[t] for t in line]) for line in lines))

            def side(l, r):
                if style == 'reuse':
                    return xs[0](l, r)
                if style == 'prior' and i:
                    return hs[i-1](xs[i](l, r))
                if style == 'both':
                    # First test then repeat the same choice, using s as well.
                    return s(lam([P, S], lambda x, u:
                                 xs[i](xs[i](l, b), xs[i](b, r))))
                assert style in ('direct', 'prior')
                return xs[i](l, r)
            return y(lam([S], lambda h: layers(hs+[h])), lam([o, o], side))
        return layers([])
    return lam([Y, T, E8, o]+[P]*n+[S]*n, build)


def before(n, expr, k, b, g, tags):
    s, y, small = supplies(k, b, g)
    e = lam([S]*8, lambda u, h, *rest: small(u, h))
    miss = K(b)
    f = (left, right, K(miss), K(miss))[k]
    u = (miss, I, I, miss)[k]
    xs = [lam([o, o], lambda l, r: tag(f(l, r))) for tag in tags]
    return expr(s, y, e, b, *xs, *([u]*n))


def inside(n, expr, m, b, z, slots):
    s = lam([C], lambda k: k(left, K(b)))
    y = lam([G, P], lambda k, v: k(lam([o], lambda x: v(x, x))))
    e = lam([S]*8, lambda u, h, *rest: rest[m](z))
    return expr(s, y, e, b, *slots, *([K(b)]*n))


def tags_at(n, expr, k, m=None):
    if m is None:
        top = lam([o, G]+[S]*n,
                  lambda b, g, *tags: before(n, expr, k, b, g, tags))
        head, args = normal(top)[1]
        assert head == 1
        node, = args
        end = n+2
    else:
        def run(b, z, *tags):
            xs = [lam([o, o], lambda l, r: tag(l)) for tag in tags]
            return inside(n, expr, m, b, z, xs)
        top = lam([o, o]+[S]*n, run)
        node = normal(top)[1]
        end = 1
    marks = []
    while node[0] >= 2 and node[0] < n+2:
        marks.append(node[0]-2)
        node, = node[1]
    assert node == (end, ())
    return marks


def initial(ws):
    return list(dict.fromkeys(ws))


def pattern(n, style):
    words = []
    for i in range(n):
        if style == 'prior':
            w = list(range(i+1))
        elif style == 'both':
            w = [i, i]
        elif style == 'reuse':
            w = [0]
        else:
            w = [i]
        words.append(w)
    return words


def join(words, line):
    return [k for i in line for k in words[i]]


def trials():
    assert order(E8) == 3
    stats = Counter()
    for n in range(3, 9):
        for style in ('direct', 'both', 'reuse', 'prior', 'flat'):
            expr = body(n, style)
            assert order(expr.ty) == 5
            words = pattern(n, style)
            tests = []
            for k in range(4):
                def test(b, g, p):
                    return before(n, expr, k, b, g, [I]*n)
                row = read(test, 0)
                check_row(row, True)
                tests.append(row)
                trace = join(words, range(n)) if k in (ROW_A, ROW_C) and style != 'flat' else []
                assert tags_at(n, expr, k) == trace
                stats['before'] += 1
            ok = True
            for m, line in enumerate(tracks(n)):
                letters = join(words, line)
                assert tags_at(n, expr, None, m) == letters
                stats['tracks'] += 1
                for j in range(len(line)+1):
                    def run(b, g, p):
                        fs = [K(K(b)) for _ in range(n)]
                        for k in line[:j]:
                            fs[k] = left
                        guard = j == len(line)
                        if not guard:
                            fs[line[j]] = K(K(p))
                        return inside(n, expr, m, b, p if guard else b, fs)
                    rest = [k for k in letters if k not in line[:j]]
                    if j < len(line):
                        passed = rest[:1] == [line[j]]
                    else:
                        passed = not rest
                        stats['guard losses'] += int(not passed)
                    ok &= passed
                    row = read(run, 1)
                    check_row(row, passed)
                    tests.append(row)
                    stats['inside'] += 1
                    stats['losses'] += int(not passed)
            assert ok == (style in ('direct', 'both', 'flat'))
            if n <= 4:
                assert (normal(pack(tests)) == normal(J)) == ok
                stats['products'] += 1
    print('typed', dict(stats))
    assert stats == {'before': 120, 'tracks': 180, 'inside': 840, 'losses': 256,
                     'guard losses': 46, 'products': 10}


def options(keys):
    return [u for i in range(len(keys)+1) for u in permutations(keys, i)]


def finite():
    stats = Counter()
    for n in range(3, 7):
        lines = tracks(n)
        # An invisible letter on a track using its word would violate the guard.
        allowed = [options([k for k in range(n) if k % 3 == i % 3]) for i in range(n)]
        for words in product(*allowed):
            stats['tuples'] += 1
            if not all(initial(join(words, l)) == l for l in lines[::2]):
                continue
            stats['forward'] += 1
            assert all(ws and max(ws) == i for i, ws in enumerate(words))
            if not all(initial(join(words, l)) == l for l in lines[1::2]):
                continue
            stats['both'] += 1
            assert words == tuple((i,) for i in range(n))
    assert stats == {'tuples': 16983, 'forward': 40, 'both': 4}
    print('after guards', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    finite()
    trials()
