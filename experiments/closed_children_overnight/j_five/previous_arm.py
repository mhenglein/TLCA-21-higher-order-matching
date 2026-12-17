"""Use a previous arm to split a mixed list. Python 3.9+, previous_arm.md."""
from collections import Counter
from functools import lru_cache

from arm_tags import (A, CT, DIRECTIONS, FAMILY, HIDDEN, MAIN, ST, TURN, YT,
                      actual, apply, callbacks, guard, pos, profile, prunings,
                      shapes, trace, words, save, stops, endpoint, demands, put)
from asymmetric import D, H, ID, INDEX, L, R, VALUES, get, literal
from bare import const, proj
from first_exit import path_test
from replay import G, I, J, S, lam, normal, o, order, pack
from rows import read
from support import check_row

# Relabel the two arms of A and X. Now the earlier arm example supplies
# all guards including those for the newly added switches.
SELF = tuple(s for s in FAMILY if s[0] in ('B', 'V'))
DUAL = ('A', R, L)
MOVE = (TURN, A, HIDDEN, DUAL)
PRI = D, H, L, R


def mirror(s):
    return s in (A, HIDDEN, DUAL)


def from_index(k):
    return k if k in (D, H) else L+R-k


def turn(s, k):
    return from_index(k) if mirror(s) else k


def mask(s, c):
    if not mirror(s):
        return c
    return sum(bit for (f, r, t), bit in INDEX.items() if get(c, (turn(s, f), r, t)))


def dark(s, b):
    y = actual(s, b)
    if not mirror(s):
        return y
    return lam([CT], lambda c: y(lam(
        ST, lambda f, r, t: c(lam([o, o], lambda u, v: f(v, u)), r, t))))


@lru_cache(None)
def profile_y(s, key):
    return apply(s, tuple(mask(s, c) for c in key))


@lru_cache(None)
def path(s, c):
    bad = [key for key in callbacks(True) if not profile_y(s, key)]

    def wins(d, q):
        return not any(d & y == d and get(x, q) for x, y in bad)
    q, early, _, _ = path_test(c, wins, VALUES, INDEX)
    return q[0], early[0]


@lru_cache(None)
def first(s, d):
    """Apply the probe with one live arm. Zero on no choice or constant p."""
    def selected(i):
        m = sum(bit for (f, r, t), bit in INDEX.items()
                if get(d, (H if f in (i, H) else D, r, t)))
        return profile_y(s, (m, m))
    ready = [i for i in DIRECTIONS if selected(i)]
    return ready[0] if len(ready) == 1 else D


def label(s, key):
    j, early = path(s, key)
    if not early:
        return MAIN
    h = first(s, key[1])
    assert h in DIRECTIONS
    assert s in MOVE or h == j
    return MAIN if h == j else j-2


def steer(y, prev, main, test, side):
    """Use the outer reply except in the selected case of the previous arm."""
    def outer(big, r, t):
        def inner(f, u, v):
            def route(i, a):
                j = 1-i
                old = side[i](proj(2, i), r, t)
                new = side[j](proj(2, j), u, v)
                choice = prev(*put((old, old), i, new))
                alt = y(lam(ST, lambda g, *ws: test(
                    const(2, g(*put((old, old), i, choice))), *ws)))
                return f(*put((alt, alt), i, a))
            changed = lam([o, o], lambda a, d: big(route(0, a), route(1, d)))
            return main(changed, lam([o], lambda z: r(u(z))),
                        lam([o], lambda z: t(v(z))))
        return y(lam(ST, inner))
    return y(lam(ST, outer))


def evaluate(s, term, old, src, before):
    def run(b, g, p):
        y = dark(s, b)
        c = lam(ST, lambda *a: term(b, g, p, *a))
        if src == 'original':
            return y(c)
        z = lam([S], lambda _: b)
        d = lam(ST, lambda *a: term(b, z, p, *a))
        keep = lambda j: c if src == 'all' or src == j else d
        pilot = const(2, p) if old == H else literal(2, old, b)
        return steer(y, pilot, keep(MAIN), d if before else c, (keep(0), keep(1)))
    return read(run, int(not before))


def test_steer():
    counts = Counter()
    assert order(lam([YT, CT], lambda y, c: y(lam(ST, lambda v, r, t: steer(
        y, v, c, c, (c, c))))).ty) == 5
    for s in SELF+MOVE:
        for before in (True, False):
            for key, term in callbacks(before).items():
                ok = bool(profile_y(s, key))
                check_row(evaluate(s, term, D, 'original', before), ok)
                counts['original'] += 1
                if not ok:
                    continue
                if before:
                    j, early = path(s, key)
                    src = label(s, key)
                    opts = (j,) if early and s in MOVE else (
                        DIRECTIONS if s in MOVE else (D, L, R))
                    counts['source', s[0], src] += 1
                else:
                    src = 'all'
                    opts = DIRECTIONS if s in MOVE else PRI
                for a in opts:
                    check_row(evaluate(s, term, a, src, before), True)
                    counts['steered', before] += 1
                if before and src != MAIN:
                    check_row(evaluate(s, term, j, MAIN, True), False)
                    counts['main fails'] += 1
    assert (counts['original'], counts['steered', True],
            counts['steered', False], counts['main fails']) == (10868, 2781, 1494, 34)
    print('steering', counts)


def nonswitch_guard():
    # New tests in the replay proof. TURN and SELF were already checked in
    # arm_tags.py. For reflected A,X use the old variables unreflected and
    # check the replay at the corresponding old R. The proof only needs the
    # actual and synthetic off-arm bullet, not the earlier first test.
    counts = Counter()

    def require(s, d, a, kind):
        assert a[0] == from_index(s[1])
        assert guard(s, d, a, 'last' if s == DUAL else 'replay')
        counts[kind] += 1
        if not get(d, a):
            counts['not a real stop'] += 1

    for s in A, HIDDEN, DUAL:
        for u, v in shapes():
            walk, _ = trace(s, u, v)
            if not walk:
                continue
            h = walk[0][0]
            assert h == s[1]
            synthetic = save(u, v, walk)
            for cut, live in prunings(v):
                d = pos(u, cut, live)
                if not apply(s, (d, d)):
                    continue
                counts['pruning'] += 1
                for a in synthetic:
                    if a[0] == from_index(h):
                        require(s, d, a, 'artificial')
            tail = v[h-2]
            for t in words(tuple(i for i in range(2) if i not in u+tail)):
                d = profile(u, v)
                key = (d | endpoint(u, h, tail+t), d)
                if not apply(s, key):
                    continue
                full, j = trace(s, u, put(v, h-2, tail+t))
                assert j == h
                counts['quiet equal'] += 1
                for a in stops(u, demands(v, full)):
                    if a[0] == from_index(h):
                        require(s, d, a, 'actual')
    assert counts == {'pruning': 484, 'artificial': 144, 'quiet equal': 23,
                      'not a real stop': 12, 'actual': 6}
    print('equal arm replies', counts)


def pair(s, mode, supply_prev=None):
    """Two actual consecutive occurrences with the same quiet direction."""
    def run(b, g):
        y = dark(s, b)

        def component(k, f, r, t):
            if s in (A, HIDDEN):
                return f(k(t if s == A else r), r(t(b)))
            if s == DUAL:
                return f(r(t(b)), k(t))
            if s == TURN:
                return f(k(r), t(b))
            if s[0] == 'B':
                return r(k(lam([o], lambda x: f(b, x))))
            if s[1] == L:
                return k(lam([o], lambda x: f(x, b)))
            return k(r)

        def top(big, a, d):
            def callback(final):
                def body(f, r, t):
                    def k(m):
                        return component(lambda n: final(lam(
                            [o], lambda x: n(m(x)))), big, a, d)
                    return component(k, f, r, t)
                return lam(ST, body)
            c, z = callback(g), callback(lam([S], lambda _: b))
            if mode == 'old':
                return y(c)
            sel = big if supply_prev is None else literal(2, supply_prev, b)
            src = 0 if s in (A, HIDDEN) else 1 if s == DUAL else MAIN
            keep = lambda i: c if mode == 'all' or i == src else z
            return steer(y, sel, keep(MAIN), z, (keep(0), keep(1)))
        return y(lam(ST, top))
    return lam([o, G], run)



def test_pairs():
    examples = MOVE + (('B', R, D), ('V', L, (D, D)), ('V', D, (ID, D)))
    good = [('old', None), ('all', None), ('new', None)]
    wrong = []
    for s in examples:
        for mode, a in [*good, ('new', L), ('new', R)]:
            expected = (s in SELF or a is None or a == (R if s == DUAL else L))
            check_row(pair(s, mode, a), expected)
            if not expected:
                wrong.append((s, a))
    assert len(wrong) == 4
    for mode, a in good:
        assert normal(pack([pair(s, mode, a) for s in examples])) == normal(J)
    for s, a in wrong:
        assert normal(pack([pair(t, 'new', a if t == s else None)
                            for t in examples])) != normal(J)
    print('consecutive calls', 5*len(examples), 'products', len(good), len(wrong))


def test_obstruction():
    u, v = (), ((0, 1), (0,))
    w, end = trace(HIDDEN, u, v)
    a = R, H, D
    assert w[:4] == ((L, 0), (R, 0), (L, 0), (L, 1))
    assert a in save(u, v, w)
    d = pos(u, ((), ()), (H, D))
    assert apply(HIDDEN, (d, d)) and not get(d, a)
    z = pos(u, ((), (1,)), (D, D))
    key = z | endpoint(u, L, (0,)), z
    assert apply(TURN, key) and get(z, (R, D, H))
    w, end = trace(TURN, u, ((0,), (1,)))
    assert end == L and (R, D, H) in stops(u, demands(((), (1,)), w))
    assert guard(HIDDEN, d, a, 'replay') and not guard(HIDDEN, d, a, 'last')
    assert not guard(TURN, z, (R, D, H), 'replay')
    assert guard(TURN, z, (R, D, H), 'last')
    print('the two incompatible demands for the same guard checked')


if __name__ == '__main__':
    test_steer()
    nonswitch_guard()
    test_pairs()
    test_obstruction()
