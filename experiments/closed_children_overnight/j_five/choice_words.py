"""Typed controls for choice_words.md, Python 3.9+, standard library."""
from collections import Counter
from itertools import product

import first_child as fc
from bare import const
from branch_sites import D, H, L, R
from first_child import C, LEFT, N, RIGHT, TYPES, Y
from replay import G, I, J, K, ROW, S, arrow, lam, normal, o, order, pack
from rows import read
from support import check_row

LL = (L, L, L)
LR = (L, R, L)
RL = (R, L, L)
TARGET = normal(ROW)


def supply(mode, b):
    if mode == 'via':
        def body(c):
            return c(LEFT, lam([o, o], lambda z, _: c(RIGHT, const(2, b), K(z))), K(b))
    elif mode == 'exit':
        def body(c):
            back = lam([o, o], lambda z, _: c(LEFT, LEFT, K(z)))
            return c(LEFT, const(2, c(RIGHT, back, K(b))), K(b))
    else:
        return fc.actual(mode, b)
    return lam([C], body)


def paired(y, main, a, b, choices):
    """Use A in every auxiliary position. None gives the full X."""
    def outer(*big):
        def inner(*small):
            def change(s, n):
                def body(*z):
                    def arm(i):
                        t = tuple(a(*small) if j == i else a(*big) for j in range(n))
                        reply = fc.probe(y, a, big, s, t)
                        return small[s](*(z[i] if i == j else reply for j in range(n)))
                    v = big[s](*(arm(i) for i in range(n)))
                    return small[s](*([v]*n))

                def weak(*z):
                    return body(*(w if i+L == choices[s] else b for i, w in enumerate(z)))
                return lam([o]*n, body if choices is None else weak)
            return main(*(change(i, n) for i, n in enumerate(N)))
        return y(lam(TYPES, inner))
    return y(lam(TYPES, outer))


def supplied(mode, b, g, older):
    u, v, w = older

    def body(f, r, t):
        if mode == 'via':
            return u(f(v(r(g(w), b)), t(b)))
        if mode == 'exit':
            return u(f(r(t(b), b), g(lam([o], lambda x: v(r(w(x), b))))))
        if mode == fc.LATE:
            return u(f(g(lam([o], lambda x: v(r(x, b)))), w(r(b, t(b)))))
        if mode == fc.DIRECT:
            return g(lam([o], lambda x: u(f(v(r(b, w(x))), b))))
        if mode == fc.REFLECT:
            return g(lam([o], lambda x: u(f(b, v(r(w(x), b))))))
        raise ValueError(mode)

    return lam(TYPES, body)


def before():
    seen = Counter()
    hits = []
    for mode, path in [(fc.LATE, LL), ('via', LL), (fc.DIRECT, LR), (fc.REFLECT, RL)]:
        def row(style, level, letters, directions=path):
            def ground(b, g, p):
                source = lam([S], lambda _: b) if level else g
                vs = (K(b), K(p if level else g(I)), I)
                old = [vs[i] for i in letters]
                y = supply(mode, b)
                c = supplied(mode, b, source, old)
                a = supplied(mode, b, lam([S], lambda _: b), old)
                if style == 'plain':
                    return y(c)
                if style == 'dark':
                    a = lam(TYPES, lambda *_: b)
                return paired(y, c, a, b, None if style == 'full' else directions)
            return read(ground, level)
        for level, letters in product((0, 1), product((D, H, L), repeat=3)):
            prev = False
            for style in ('plain', 'weak', 'full'):
                t = row(style, level, letters)
                ok = normal(t) == TARGET
                assert not prev or ok, (mode, level, letters, style)
                check_row(t, ok)
                if ok and not prev and style != 'plain':
                    seen['improved'] += 1
                prev = ok
                seen['tests'] += 1
                seen['hits'] += int(ok)
                if not level and letters == LL:
                    assert ok
                    if style == 'weak':
                        hits.append(t)
        if mode != 'via':
            def initial(b, z, *old):
                c = supplied(mode, b, lam([S], lambda _: z), old)
                y = supply(mode, b)
                return paired(y, c, lam(TYPES, lambda *_: b), b, path)

            def original(b, z, *old):
                return supply(mode, b)(supplied(mode, b, lam([S], lambda _: z), old))
            ty = [o, o, S, S, S]
            first = normal(lam(ty, initial))[1]
            assert first == normal(lam(ty, original))[1]
            seen['outer'] += 1
        if mode in ('via', fc.LATE):
            check_row(row('dark', 0, LL), False)
            seen['missing sides'] += 1
        first_wrong = (R if path[0] == L else L,) + path[1:]
        check_row(row('weak', 0, LL, first_wrong), False)
        seen['opposite'] += 1
    assert normal(pack(hits)) == normal(J) and len(hits) == 4
    return seen


def edge():
    def row(mode, style, path=LL):
        def term(b, g, p):
            y = supply(mode, b)
            m = supplied(mode, b, g, (I, I, I))
            if style == 'single':
                def single(f, r, t):
                    return f(r(g(I), b), b) if mode == 'via' else f(b, g(I))
                return y(lam(TYPES, single))
            if style == 'plain':
                return y(m)
            return paired(y, m, m, b, path)
        return read(term, 0)
    for mode in ('exit', 'via'):
        check_row(row(mode, 'plain'), True)
        check_row(row(mode, 'single'), False)
    check_row(row('via', 'weak'), True)
    check_row(row('exit', 'weak', RL), False)
    check_row(row('exit', 'weak', LL), False)

    def arm(mode):
        def read_names(b, l, r):
            return supply(mode, b)(lam(TYPES, lambda f, *_: f(l, r)))
        return normal(lam([o]*3, read_names))[1]
    assert arm('via') == arm('exit') == (1, ())
    return 'two L readings, two failures of the one-path test, seven typed rows'


def first(w):
    return tuple(dict.fromkeys(w))


def sides():
    seen = Counter()
    for mode, tree in product(range(5), (
        fc.RUN, fc.SHORT, (0, (1, H, D), (1, D, (2, D))),
        (2, (0, (1, D, H), (1, H, H))), (1, (0, D, H), (2, (0, H, H))),
        (0, (1, (2, H), H), (1, (2, D), (2, H))),
        (1, (2, (0, D, H)), (2, (0, H, D))),
        (2, (1, (0, H, D), (0, H, H)))
    )):
        visits, end = fc.trace(mode, tree)
        path = fc.spine(visits)
        h = tuple(max(i, L) for i in fc.point(tree, path))
        paths = tuple(fc.nodes(tree))

        def open_word(style):
            def term(b, p, *marks):
                c = fc.term(tree, b, p, dict(zip(paths, marks)))
                y = supply(mode, b)
                return y(c) if style == 'plain' else paired(
                    y, c, c, b, h if style == 'weak' else None)
            q = normal(lam([o, o]+[S]*len(paths), term))[1]
            labels = []
            while q[1]:
                labels.append(paths[q[0]-2])
                q, = q[1]
            return first(labels), q[0]

        plain = open_word('plain')
        assert plain == (first(visits), end)
        weak, full = [open_word(style) for style in ('weak', 'full')]
        for before_word, after_word in ((plain, weak), (weak, full)):
            a, a_end = before_word
            d, d_end = after_word
            # Exact comparison of inside hits for arbitrary guard settings.
            assert d[:len(a)] == a
            if a_end == H:
                assert d == a and d_end == H
        seen['open'] += 3
        seen['hits'] += int(end == H)
        seen['change'] += int(plain != full)
        seen['repeated'] += int(len(visits) != len(plain[0]))
        seen['varying child'] += int(any(
            len({x[-1] for x in visits if x and x[:-1] == w}) > 1 for w in paths))

        for cut in first(visits):
            def term(b, g, p):
                marks = {w: K(p) if w == cut else I for w in paths}
                c = fc.term(tree, b, p, marks)
                return paired(supply(mode, b), c, c, b, h)
            check_row(read(term, 1), True)
            seen['typed cuts'] += 1
    assert seen['hits'] > 0 and seen['varying child'] > 0 and seen['repeated'] > 0
    return seen


def reserved():
    """At N, the first arm can be revisited before g. Test the saved list."""
    import paid_path as pp

    def trial(b, g, p, keep, endpoint):
        def main(f, r, s, v):
            return f(r(endpoint(b, g, p)), s(b) if keep else b)
        return pp.supply('N', b)(lam(pp.ST, main))

    for keep in (True, False):
        check_row(read(lambda b, g, p: trial(b, g, p, keep, lambda x, t, _: t(I)), 0),
                  keep)
        check_row(read(lambda b, g, p: trial(b, g, p, keep, lambda x, t, z: z), 1),
                  keep)
    # Same erased callback with cut before s instead of on the path to g.
    def outside(b, g, p):
        return pp.supply('N', b)(lam(pp.ST, lambda f, r, s, v: f(r(b), p)))
    check_row(read(outside, 1), True)

    def rerun(b, g, p, saved):
        d = K(b)
        prev = (K(K(p)), d, d, d), (LEFT, K(p), d, d), (RIGHT, d, K(p), d), (LEFT, I, d, d)
        big = prev[saved]

        def main(f, r, s, v):
            return f(r(b), p)
        m = lam(pp.ST, main)
        y = pp.supply('N', b)
        return y(lam(pp.ST, lambda *small: m(*pp.mix(big, small, 'N', m, m, y, y(m)))))
    for i in range(4):
        check_row(read(lambda b, g, p: rerun(b, g, p, i), 1), True)
    return 'two before checks, three inside checks and four saved tests at N'


def deadlines():
    # Same positions can be used in opposite orders. A mark requests
    # the same index on all tracks. The earliest guard may differ.
    def tagged(seq):
        return first(k for _, _, k in seq)

    tracks = ('aupvcq', 'cvqpua', 'avpqu')
    totals = Counter()
    for gap_values in product(('', '0', '1', '01', '10'), repeat=4):
        gaps = dict(zip('auvc', gap_values))
        for fixed in product('01', repeat=2):
            marks = dict(zip('pq', fixed))
            before = [tuple((j, i, k) for j in w for i, k in enumerate(gaps.get(j, '')))
                      for w in tracks]
            guards = [tuple((j, i, k) for j in w
                            for i, k in enumerate(marks.get(j, gaps.get(j))))
                      for w in tracks]
            kept = set()
            for stream in guards:
                for index in '01':
                    place = next((s for s in stream if s[2] == index), None)
                    if place is not None:
                        kept.add(place)
            assert len(kept) <= len(tracks)*2
            early = set()
            for j, index in marks.items():
                if all(any(s[2] == index and w.index(s[0]) < w.index(j) for s in stream)
                       for w, stream in zip(tracks, before) if j in w):
                    early.add(j)
            for w, stream in zip(tracks, guards):
                assert tagged(stream) == tagged(s for s in stream if s in kept)
                assert tagged(stream) == tagged(s for s in stream if s[0] not in early)
                for pos in marks:
                    if pos in w:
                        assert any(x[2] == marks[pos] and x in kept and
                                   w.index(x[0]) <= w.index(pos) for x in stream)
            totals['trials'] += 1
            totals['free payments'] += len(early)
            totals['max guards'] = max(totals['max guards'], len(kept))
    return totals


if __name__ == '__main__':
    assert tuple(map(order, (o, S, G, C, Y, J.ty, arrow(Y, o)))) == (1, 2, 3, 3, 4, 4, 5)
    print('before and shift', dict(before()))
    print('boundary', edge())
    print('reserved', reserved())
    print('inside', dict(sides()))
    print('first places', dict(deadlines()))
