"""Recover a selector by using the earlier test. See saved_test.md."""
from collections import Counter
from functools import lru_cache

from arm_tags import (A, CT, HIDDEN, MAIN, ST, TURN, actual, apply,
                      callbacks, get)
from asymmetric import D, H, ID, INDEX, L, R, VALUES, literal
from bare import const, proj
from first_exit import EXIT, LATE, PATH, path_test
from previous_arm import SELF, steer
from replay import G, I, J, K, S, lam, normal, o, pack
from rows import read
from support import check_row

WIDE = 'extra'
CHANGE = 'change'
CASES = SELF + (A, HIDDEN, TURN, WIDE, CHANGE)


def supply(s, b):
    if s == WIDE:
        i, j, z = proj(2, 0), proj(2, 1), K(b)
        return lam([CT], lambda c: c(
            i, K(c(j, z, lam([o], lambda x: c(i, I, K(x))))),
            K(c(const(2, b), z, I))))
    if s == CHANGE:
        return lam([CT], lambda c: c(
            proj(2, 0), K(c(proj(2, 1), I, K(b))), K(b)))
    return actual(s, b)


@lru_cache(None)
def value(s, key):
    c, d = key
    if s == WIDE:
        h = H if get(c, (L, ID, D)) else ID if get(d, (L, ID, H)) else D
        return get(c, (L, get(c, (R, D, h)), get(c, (D, D, ID))))
    if s == CHANGE:
        return get(c, (L, get(c, (R, ID, D)), D))
    return apply(s, key)


@lru_cache(None)
def route(s, key):
    bad = [p for p in callbacks(True) if not value(s, p)]

    def wins(mask, q):
        return not any(mask & d == mask and get(c, q) for c, d in bad)
    q, early, core, head = path_test(key, wins, VALUES, INDEX)
    a = PATH if value(s, core) else LATE if value(s, (head, head)) else EXIT
    if not early[0]:
        assert a == PATH
        return a, MAIN, q, early
    mask = key[1]
    choices = []
    for h in L, R:
        m = sum(bit for (f, r, t), bit in INDEX.items()
                if get(mask, (H if f in (h, H) else D, r, t)))
        if value(s, (m, m)):
            choices.append(h)
    h, = choices
    assert h == q[0] or a == EXIT
    return a, MAIN if h == q[0] else q[0]-2, q, early


def slot(a, b, p):
    f, r, t = a
    u = const(2, p) if f == H else literal(2, f, b)
    return u, (K(b), K(p), I)[r], (K(b), K(p), I)[t]


def cap(test, x, r, t):
    return lam([o, o], lambda l, m: test(const(2, x(l, m)), r, t))


def raw_or_covered(s, term, src, prev, before):
    def row(b, g, p):
        y = supply(s, b)
        c = lam(ST, lambda *a: term(b, g, p, *a))
        if src == 'raw':
            return y(c)
        z = lam([S], lambda _: b)
        d = lam(ST, lambda *a: term(b, z, p, *a))
        keep = lambda i: c if i == src or src == 'all' else d
        k = const(2, p) if prev == H else literal(2, prev, b)
        return steer(y, k, keep(MAIN), d, (keep(0), keep(1)))
    return read(row, int(not before))


def typed():
    counts, misses, tags = Counter(), Counter(), Counter()
    for s in CASES:
        for before in True, False:
            for key, term in callbacks(before).items():
                ok = bool(value(s, key))
                check_row(raw_or_covered(s, term, 'raw', D, before), ok)
                counts['original'] += 1
                if not ok:
                    continue
                if before:
                    cls, src, q, early = route(s, key)
                    tags[s, cls] += 1
                    opts = (q[0],) if early[0] else (D, L, R)
                else:
                    src, opts = 'all', (H, L, R)
                    try_zero = raw_or_covered(s, term, src, D, False)
                    hit = normal(try_zero) == normal(lam([o, G], lambda b, g: g(I)))
                    check_row(try_zero, hit)
                    if not hit:
                        misses[s] += 1
                        assert s not in SELF
                for a in opts:
                    check_row(raw_or_covered(s, term, src, a, before), True)
                    counts['operation', before] += 1
    assert counts == {'original': 11362, ('operation', True): 1593,
                      ('operation', False): 1329}
    assert misses == {A: 6, HIDDEN: 6, WIDE: 6, TURN: 4}
    assert all(not tags[s, LATE] for s in CASES if s != TURN)
    assert (tags[TURN, LATE], tags[WIDE, EXIT], tags[CHANGE, EXIT]) == (5, 14, 15)
    print('terms', counts, 'missing', misses)
    print([(s, *(tags[s, v] for v in (PATH, EXIT, LATE)))
           for s in CASES if s not in SELF])


def check_cap():
    # On an old successful inside assignment the recovered slot is
    # either a projection or H. Determine which with separate ground holes.
    def inspect(rep, a, inside):
        def term(b, p, l, r):
            c = lam(ST, lambda *xs: rep(b, lam([S], lambda _: b), p, *xs))
            old = cap(c, *slot(a, b, p))
            return old(l, r)
        _, (i, args) = normal(lam([o]*4, term))
        assert not args and (i in (H, L, R) if inside else i == a[0])
        return i

    cnt = Counter()
    seen = set()
    for (d, _), t in callbacks(False).items():
        for a in VALUES:
            if get(d, a):
                cnt['inside', inspect(t, a, True)] += 1
    for s in CASES:
        for key, t in callbacks(True).items():
            if not value(s, key):
                continue
            _, _, q, early = route(s, key)
            if early[0] and (q, key) not in seen:
                seen.add((q, key))
                cnt['early', inspect(t, q, False)] += 1
    assert cnt == {('inside', H): 1696, ('inside', R): 502, ('inside', L): 502,
                   ('early', L): 184, ('early', R): 184}
    print('lifted', cnt)


def control(i):
    def body(b, g, p):
        y = supply(WIDE, b)
        a = lam(ST, lambda f, r, t: t(p))
        lose = lam(ST, lambda f, r, t: t(f(p, p)))
        d = lam(ST, lambda f, r, t: f(r(p), t(b)))
        z = const(2, b)
        covered = cap(a, z, K(b), I)
        empty = cap(lam(ST, lambda f, r, t: b), z, K(b), K(b))
        return (y(a), y(lose), y(d), steer(y, z, d, d, (d, d)),
                steer(y, covered, d, d, (d, d)), steer(y, empty, d, d, (d, d)))[i]
    return read(body, 1)


def pair(s, how):
    assert s in (WIDE, TURN)

    def build(b, g):
        y = supply(s, b)
        z = lam([S], lambda _: b)

        def make(old, a, d, final):
            def next_step(f, r, t):
                def go(fn):
                    def write(k):
                        u = lam([o], lambda x: fn(k(x)))
                        return final(u)
                    return (old(a(d(b)), write(d)) if s == WIDE
                            else old(write(a), d(b)))
                return f(r(t(b)), go(t)) if s == WIDE else f(go(r), t(b))
            return lam(ST, next_step)

        def outer(old, a, d):
            c, cb = (make(old, a, d, m) for m in (g, z))
            if how == 'original':
                return y(c)
            before = lam(ST, lambda *v: y(make(*v, z)))
            keep = cap(before, old, a, d)
            if how == 'opposite':
                keep = lam([o, o], lambda q, w: old(w, q))
            return (steer(y, keep, cb, cb, (cb, c)) if s == WIDE
                    else steer(y, keep, c, cb, (cb, cb)))
        return y(lam(ST, outer))
    return lam([o, G], build)


def cross(how):
    """A later shift can invalidate the recovered slot at an omitted f."""
    def run(b, g):
        y, mid = supply(WIDE, b), supply(TURN, b)
        z = lam([S], lambda _: b)

        def step(gg, key):
            def current(h, a, d):
                def make(f, r, t, head):
                    return h(head(a), f(r(d(b)), t(b)))
                c = lam(ST, lambda *u: make(*u, gg))
                if key is None:
                    return y(c)
                test = lam(ST, lambda *u: make(*u, z))
                return steer(y, key, c, test, (test, test))
            return mid(lam(ST, current))

        def body(o0, r0, t0):
            key = cap(lam(ST, lambda *_: step(z, None)), o0, r0, t0)
            if how == 'raw':
                return step(g, None)
            if how == 'project':
                key = proj(2, 0)
            return step(g, key)
        return y(lam(ST, body))
    return lam([o, G], run)


def controls():
    for i in range(6):
        check_row(control(i), i in (0, 2, 4))
    for how in ('original', 'recovered', 'opposite'):
        rows = [pair(s, how) for s in (WIDE, TURN)]
        for r in rows:
            check_row(r, how != 'opposite')
        assert (normal(pack(rows)) == normal(J)) == (how != 'opposite')
    for how in 'raw', 'project', 'recovered':
        check_row(cross(how), how != 'recovered')
    print('6 inside, 6 pairs, 3 products, 3 intervening calls')


if __name__ == '__main__':
    typed()
    check_cap()
    controls()
