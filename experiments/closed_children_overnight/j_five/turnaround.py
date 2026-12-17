"""Testing the reply on a return to the first arm. See turnaround.md."""
from collections import Counter
from functools import lru_cache

from arm_tags import (A, HIDDEN, MAIN, ST, demands, endpoint, pos,
                      profile, prunings, put, save, shapes, word, words)
from asymmetric import D, H, L, R, ID, callbacks, get
from bare import const, proj
from previous_arm import SELF
from replay import G, I, J, S, arrow, lam, normal, o, order, pack
from rows import read
from saved_test import CHANGE, TURN, WIDE, route, supply, value
from support import check_row
from visible import GLOBAL, RHS, TYPES, example, source

FAMILY = SELF + (A, WIDE, TURN, CHANGE)
DIRECTIONS = L, R


def paired(spec, exchange, b):
    y = supply(spec, b)
    if not exchange:
        return y

    def convert(c):
        return y(lam(ST, lambda f, *r: c(
            lam([o, o], lambda u, v: f(v, u)), *r)))
    return lam([arrow(*ST, o)], convert)


def turn(types, y, main, test, side, b, j=1):
    """Use the indicated fresh unary on a turn away from the first arm."""
    def outer(x, *big):
        def inner(f, *small):
            def start(i, z):
                stay = side[i](proj(2, i), *big)
                reply = small[j](b)
                choice = y(lam(types, lambda a, *w: test(
                    const(2, a(*put((stay, stay), i, reply))), *w)))
                return f(*put((choice, choice), i, z))

            def unary(a, d):
                return lam([o], lambda z: a(d(z)))

            change = lam([o, o], lambda l, r: x(start(0, l), start(1, r)))
            return main(change, *(unary(a, d) for a, d in zip(big, small)))
        return y(lam(types, inner))
    return y(lam(types, outer))


def row(s, before, t, src, exchange=False, j=1):
    def run(b, g, p):
        y = paired(s, exchange, b)

        def term(gg):
            def apply(f, *r):
                h = lam([o, o], lambda u, v: f(v, u)) if exchange else f
                return t(b, gg, p, h, *r)
            return lam(ST, apply)

        c = term(g)
        if src == 'plain':
            return y(c)
        d = term(lam([S], lambda _: b))
        sides = [c if not before or src == (1-i if exchange else i) else d
                 for i in range(2)]
        main = c if not before or src == MAIN else d
        return turn(ST, y, main, d if before else c, sides, b, j)
    return read(run, int(not before))


def typed():
    counts = Counter()
    for s in FAMILY + (HIDDEN,):
        for exchange in ((False,) if s in SELF else (False, True)):
            for before in (True, False):
                for k, t in callbacks(before).items():
                    success = bool(value(s, k))
                    check_row(row(s, before, t, 'plain', exchange), success)
                    counts['plain'] += 1
                    if not success:
                        continue
                    kind, src = (route(s, k)[:2] if before else ('inside', MAIN))
                    r = row(s, before, t, src, exchange)
                    hit = normal(r) == normal(lam([o, G], lambda b, g: g(I)))
                    check_row(r, hit)
                    if s != HIDDEN:
                        assert hit
                    counts[kind, hit] += 1
                    if s == HIDDEN:
                        check_row(row(s, before, t, src, exchange, 0), True)
                        counts['other reply'] += 1
                    else:
                        counts['family hits'] += 1
    assert counts['plain'] == 13832 and counts['family hits'] == 1672
    assert counts['other reply'] == 148
    assert counts['exit', False] == 18 and counts['inside', False] == 12
    print('terms', counts)


@lru_cache(None)
def tagged(s, u, v):
    labels = [(i, d) for i in DIRECTIONS for d in range(len(v[i-2])+1)]

    def run(b, l, a, *ts):
        marks = dict(zip(labels, ts))

        def body(f, *r):
            args = []
            for i, seq, t in zip(DIRECTIONS, v, (l, a)):
                t = marks[i, len(seq)](t)
                for p in reversed(range(len(seq))):
                    t = marks[i, p](r[seq[p]](t))
                args.append(t)
            return word(u, r, f(*args))
        return supply(s, b)(lam(ST, body))

    _, result = normal(lam([o]*3+[S]*len(labels), run))
    visits = []
    while result[1]:
        visits.append(labels[result[0]-3])
        result, = result[1]
    return tuple(visits), (D, L, R)[result[0]]


def turns():
    counts = Counter()

    def check(s, u, v, visits, phase):
        h = visits[0][0]
        for a in save(u, v, visits)[1:]:
            if a[0] not in (D, H, h):
                assert a[1 if s == HIDDEN else 2] == H, (s, u, v, visits, a)
                counts[phase, s == HIDDEN] += 1

    for s in FAMILY + (HIDDEN,):
        for u, v in shapes():
            visits, _ = tagged(s, u, v)
            if visits:
                check(s, u, v, visits, 'shape')
                for cut, live in prunings(v):
                    t = pos(u, cut, live)
                    if value(s, (t, t)):
                        counts['pruning'] += 1
                        check(s, u, v, visits, 'pruning')
            cm = profile(u, v)
            for j, part in zip(DIRECTIONS, v):
                for tail in words(tuple(i for i in (0, 1) if i not in u+part)):
                    k = cm | endpoint(u, j, part+tail), cm
                    if not value(s, k):
                        continue
                    more = put(v, j-2, part+tail)
                    walk, dest = tagged(s, u, more)
                    assert dest == j and (j, len(part)) in walk
                    h = walk[0][0]
                    assert h in DIRECTIONS
                    if h == j:
                        # Here all off-arm stops can be needed, even on return.
                        for i, seq in zip(DIRECTIONS, demands(v, walk)):
                            if i != h and seq:
                                assert seq == ((0,) if s == HIDDEN else (1,))
                    check(s, u, more, walk, 'same' if j == h else 'switch')
                    counts['before', j == h] += 1
    assert counts == {'pruning': 2312, ('before', True): 273,
                      ('before', False): 21, ('pruning', False): 140,
                      ('pruning', True): 48, ('shape', False): 12,
                      ('shape', True): 4, ('same', False): 8,
                      ('same', True): 2, ('switch', False): 4,
                      ('switch', True): 2}
    print('positions', counts)


def challenge(s, j):
    assert s in (TURN, HIDDEN, WIDE)
    def run(b, g):
        y = supply(s, b)

        def test(head):
            def body(f, r, t):
                return (f(head(r), t(b)) if s == TURN
                        else f(r(t(b)), head(r if s == HIDDEN else t)))
            return lam(ST, body)

        c, d = test(g), test(lam([S], lambda _: b))
        if j is None:
            return y(c)
        return turn(TYPES, y, c if s == TURN else d, d,
                    (d, d if s == TURN else c), b, j)
    return lam([o, G], run)


def schemes():
    def build(y, e, b):
        return y(lam(TYPES, lambda *a: y(lam(TYPES, lambda *d: final(
            y, lam(TYPES, lambda *v: e(*a, *d, *v)), b)))))

    def final(y, c, b):
        return turn(TYPES, y, c, c, (c, c), b)

    m = lam([GLOBAL, RHS, o], build)
    assert order(m.ty) == 5
    rows = [lam([o, G], lambda b, g: m(source(i, b), example(i, b, g), b))
            for i in range(8)]
    for x in rows:
        check_row(x, True)
    assert normal(pack(rows)) == normal(J)
    for j in (None, 0, 1):
        for s in (WIDE, HIDDEN, TURN):
            t = challenge(s, j)
            check_row(t, j is None or j == int(s != HIDDEN))
    print('eight rows and product with no old choice, nine reply checks')


if __name__ == '__main__':
    turns()
    typed()
    schemes()
