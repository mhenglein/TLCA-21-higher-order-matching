"""Inside replies on the common tree. See common_arm.md. Python 3.9+."""
from collections import Counter
from functools import lru_cache
from itertools import product

from arm_tags import (A, CT, DIRECTIONS, HIDDEN, MAIN, ST, TURN, YT, actual,
                      agreement, apply, at, callbacks, demands, endpoint, get,
                      pos, primary, profile, prunings, put, save, shapes,
                      shorten, stops, sufficient, trace, words)
from asymmetric import D, H, L, R, literal
from bare import const, proj
from previous_arm import SELF, steer
from replay import I, J, K, S, lam, normal, o, order, pack
from rows import read
from support import check_row

SWITCH = A, HIDDEN, TURN
CASES = tuple((s, False) for s in SELF) + tuple(product(SWITCH, (False, True)))
BLANK = ((), ())


def flip(f):
    return lam([o, o], lambda a, b: f(b, a))


def orient(y, mirror):
    if not mirror:
        return y
    return lam([CT], lambda c: y(lam(
        ST, lambda f, r, t: c(flip(f), r, t))))


def exchange(c, mirror):
    if not mirror:
        return c
    return lam(ST, lambda f, r, t: c(flip(f), r, t))


def run_inner(y, saved, c, test, common, replace=None):
    big, a, d = saved

    def inner(f, r, t):
        def branch(i, z):
            k = 1-i
            newer = test(proj(2, k), r, t)
            older = common(proj(2, i), a, d) if replace is None else replace
            val = y(lam(ST, lambda h, *xs: test(
                const(2, h(*put((older, older), i, newer))), *xs)))
            return f(*put((val, val), i, z))

        def collect(u, v, w, x, z):
            return c(lam([o, o], lambda l, j: u(big(v(l), w(j)))), x, z)
        return lam([S]*5, collect)(
            lam([o], lambda z: f(z, z)),
            *(lam([o], lambda z: branch(i, z)) for i in range(2)),
            lam([o], lambda z: r(a(z))), lam([o], lambda z: t(d(z))))
    return y(lam(ST, inner))


def start(y, c, test, common):
    return y(lam(ST, lambda *a: run_inner(y, a, c, test, common)))


@lru_cache(None)
def check_reply(cm, a):
    assert get(cm, a)

    def unit(b, g, p):
        t = callbacks(False)[cm, cm]
        return t(b, g, p, proj(2, a[0]-2),
                 *((K(b), K(p), I)[i] for i in a[1:]))
    check_row(read(unit, 1), True)


def inside(s, u, v, w, counts):
    h = w[0][0]
    saved = save(u, v, w)
    sufficient(s, saved)
    common = profile(u, v)
    for cut, live in prunings(v):
        d = pos(u, cut, live)
        if not apply(s, (d, d)):
            continue
        counts['prunings'] += 1
        partial, j = shorten(cut, live, w)
        fresh = (at(u, j, cut[j-2]), *stops(u, demands(cut, partial)))
        sufficient(s, fresh)
        for a in saved:
            if a[0] not in (D, H, h):
                assert s in SWITCH
                check_reply(common, a)
                counts['off inside'] += 1
                if not get(d, a):
                    counts['only common'] += 1
                used = (at(u, h), *stops(u, BLANK))
            elif a[0] == D:
                used = (at(u), *(at(u[:k], hit=i) for k, i in enumerate(u)))
            else:
                used = fresh
            sufficient(s, used)
            for b in used:
                if a[0] == h and b[0] not in (D, H, h):
                    assert get(d, b)
                x = agreement(a, b, h)
                assert x[0] in (D, H, h) and get(d, x)
                counts['cross'] += 1


def before(s, u, v, h, counts):
    tail = v[h-2]
    d = profile(u, v)
    for t in words(tuple(i for i in range(2) if i not in u+tail)):
        key = d | endpoint(u, h, tail+t), d
        if not apply(s, key):
            continue
        w, j = trace(s, u, put(v, h-2, tail+t))
        assert j == h
        counts['early main'] += 1
        for a in stops(u, demands(v, w)):
            if a[0] not in (D, H, h):
                assert s in SWITCH
                check_reply(d, a)
                counts['off shift'] += 1


def probes():
    counts = Counter()
    for s in SELF+SWITCH:
        for u, v in shapes():
            w, _ = trace(s, u, v)
            if not w:
                continue
            h = w[0][0]
            if s in SWITCH:
                assert h == L
                counts['same probe'] += 1
            inside(s, u, v, w, counts)
            before(s, u, v, h, counts)
    assert counts == {'cross': 14228, 'prunings': 1992, 'early main': 259,
                      'off inside': 140, 'same probe': 79, 'only common': 12,
                      'off shift': 8}
    print('shapes up to reflection', counts)


def typed():
    counts = Counter()
    assert order(lam([YT, CT, CT, CT], start).ty) == 5
    for s, mirror in CASES:
        for b4 in True, False:
            for key, rep in callbacks(b4).items():
                def check(mode, k=D):
                    def row(b, g, p):
                        y = orient(actual(s, b), mirror)
                        z = lam([S], lambda _: b)
                        c, d = (exchange(lam(ST, lambda *a: rep(b, m, p, *a)),
                                         mirror) for m in (g, z))
                        if mode == 'original':
                            return y(c)
                        if mode == 'common':
                            return start(y, c, d, d)
                        old = literal(2, k, b)
                        i = k-2
                        return steer(y, old, d, d, put((d, d), i, c))
                    ok = apply(s, key) if mode == 'original' else True
                    check_row(read(row, int(not b4)), ok)
                    counts[mode, b4] += 1

                check('original')
                if not apply(s, key):
                    continue
                src = primary(s, key) if b4 else MAIN
                if src == MAIN:
                    check('common')
                else:
                    assert s in SWITCH
                    check('split', 3-src if mirror else src+2)
    assert counts == {('original', True): 8256, ('original', False): 3600,
                      ('common', True): 1051, ('common', False): 465,
                      ('split', True): 50}
    print('applications on', len(CASES), 'supplies', counts)


def two_arms(s, mode):
    """Use the same written argument on the two X prunings and on T."""
    def run(b, g, p):
        y = actual(TURN if s == 2 else HIDDEN, b)
        # Retained literal w, older unary a, u, v, and an earlier written
        # selector x possibly missed rather than read. Its projection is L.
        w = proj(2, 1 if s == 2 else 0)
        a = K(p) if s == 0 else I
        u = K(b) if s == 0 else I
        v = K(p) if s == 1 else K(b)
        x = const(2, b) if s == 0 else proj(2, 0)

        def body(g0, a0, u0, v0, x0):
            def term(f, r, t):
                return f(a0(w(r(t(b)), g0(r))),
                         u0(x0(w(r(v0(b)), t(b)), b)))
            return lam(ST, term)
        z = lam([S], lambda _: b)
        c, d = body(g, a, u, v, x), body(z, a, u, v, x)
        new = lam([o, o], lambda q, r: y(lam(ST, lambda f, *_: f(q, r))))
        common = body(z, I, I, I, new)
        if mode == 'original':
            return y(c)
        if mode == 'double':
            return start(y, c, d, common)
        y0 = proj(2, 1), K(p if s != 2 else b), K(b if s != 2 else p)
        if mode == 'old':
            return d(*y0)
        if mode == 'guard':
            return common(*y0)
        if mode == 'keep-x':
            return body(z, I, I, I, x)(*y0)
        if mode == 'fix-w':
            # Overwrite w by L in the *lift*, keeping its two real values above.
            w = proj(2, 0)
            return body(z, I, I, I, new)(*y0)
        assert mode == 'forced'
        return run_inner(y, y0, d, d, common)
    return read(run, int(s != 2 or mode not in ('original', 'double')))


def examples():
    good = ('original', 'double', 'guard', 'forced')
    for s in range(3):
        for mode in good:
            check_row(two_arms(s, mode), True)
        for mode in 'keep-x', 'old', 'fix-w':
            check_row(two_arms(s, mode), s != (2 if mode == 'fix-w' else 0))
    for mode in good:
        assert normal(pack([two_arms(s, mode) for s in range(3)])) == normal(J)
    for mode in 'keep-x', 'old', 'fix-w':
        assert normal(pack([two_arms(s, mode) for s in range(3)])) != normal(J)
    print('21 common-body comparisons and 7 products')


if __name__ == '__main__':
    probes()
    typed()
    examples()
