"""One branching slot with a variable unary prefix. See prefix_unaries.md."""
from collections import Counter
from itertools import permutations, product

from arms import direction
from bare import basic, const, proj, signs
from catalogue import BEFORE, INSIDE, catalogue, moves, print_supply
from filtering import put
from older import trim
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import at, callback, read
from support import check_row

MAIN = -1
ORIGINAL = -2


def slots(n, k):
    return [basic(n)]+[S]*k


def word(t, hs, end):
    for i in reversed(t):
        end = hs[i](end)
    return end


def body(n, k, saved, fresh, main, side, test, mode='mixed'):
    """Only the saved branching selector crosses the interface at full arity."""
    big, *old = saved
    f, *hs = fresh
    us = [lam([o], lambda z: f(*([z]*n)))]
    for i in range(n):
        us.append(lam([o], lambda z: f(*(
            z if j == i else side[j](proj(n, j), *hs) for j in range(n)))))

    for i in range(k):
        def implement(z):
            if mode == 'fresh' or (isinstance(mode, frozenset) and i not in mode):
                return hs[i](z)
            if mode == 'both':
                return hs[i](old[i](z))
            assert mode == 'mixed' or isinstance(mode, frozenset)
            r = put((I,)*k, i, K(old[i](z)))
            return hs[i](test(const(n, z), *r))
        us.append(lam([o], implement))

    def consume(u, *vs):
        def proxy(*args):
            return u(big(*(v(t) for v, t in zip(vs[:n], args))))
        return main(lam([o]*n, proxy), *vs[n:])
    op = lam([S]*len(us), consume)
    assert order(op.ty) == 3
    return op(*us)


def inner(n, k, y, saved, active, dark, src, mode='mixed'):
    main = active if src == MAIN else dark
    side = tuple(active if j == src else dark for j in range(n))
    return y(lam(slots(n, k), lambda *h: body(n, k, saved, h, main, side, dark, mode)))


def place(n, k, y, active, dark, src, mode='mixed'):
    if src == ORIGINAL:
        return y(active)
    return y(lam(slots(n, k), lambda *v: inner(n, k, y, v, active, dark, src, mode)))


def joint():
    """Check every permitted success, including some on supplies outside the test."""
    totals = Counter()
    # With one unary the only forbidden word test is y (lambda f h. g h).
    late = sum(at(f, 2) for f in range(4))
    assert late in BEFORE
    for before, inside, code in catalogue():
        accepted = not before[late]
        totals['supplies', accepted] += 1
        win = frozenset(t for t in BEFORE if before[t])
        for level, cbs, data in ((0, BEFORE, before), (1, INSIDE, inside)):
            for t, rep in cbs.items():
                if not data[t]:
                    continue
                src = MAIN
                if not level:
                    root = signs(win, t)[0]
                    j, h = trim(t, moves(win, t)[0][0])
                    if root is None and h == 2:
                        assert not accepted
                        totals['excluded'] += 1
                        continue
                    if root == 0 and j != direction(inside):
                        assert j in (2, 3) and direction(inside)
                        src = j-2
                def run(b, g, p):
                    y = print_supply(code, b)
                    c = callback(rep, b, g, p)
                    d = callback(rep, b, lam([S], lambda _: b), p)
                    return place(2, 1, y, c, d, src)
                check_row(read(run, level), True)
                totals['inside' if level else 'main' if src == MAIN else 'switch',
                       accepted] += 1
    assert totals == {('supplies', True): 198, ('supplies', False): 87,
                      ('main', True): 2511, ('main', False): 1032,
                      ('switch', True): 384, ('switch', False): 160,
                      ('inside', True): 2019, ('inside', False): 910,
                      'excluded': 93}
    print('catalogue', dict(totals))


def supply(n, k, case, b):
    ct = arrow(*slots(n, k), o)
    fl, fr = proj(n, 0), proj(n, n-1)
    stop, miss = const(n, b), K(b)
    dead, live = (miss,)*k, (I,)*k

    def y(c):
        if case == 'switch':
            last = lam([o], lambda x: c(fl, *put(live, k-1, K(x))))
            start = K(c(fr, *put(dead, k-1, last)))
            return c(fl, *put(dead, 0, start))
        if case == 'return':
            return c(stop, *put(dead, 0, K(c(fl, *put(dead, 0, I)))))
        if case == 'literal':
            return c(fr, *dead)
        if case == 'relay':
            def repeat(i):
                return lam([o], lambda x: c(stop, *put(live, i, K(x))))
            return c(fr, *(repeat(i) for i in range(k)))
        if case == 'blind':
            return c(stop, *put(dead, 0, I))
        raise ValueError(case)
    return lam([ct], y)


def argument(n, k, case, b, g, path=None, cut=None):
    def c(f, *rs):
        if case == 'switch':
            root = word(range(k), rs if cut is None else put(rs, cut, K(b)), b)
            return f(*put(put((b,)*n, 0, root), n-1, g(rs[-1])))
        if case == 'return':
            return rs[0](g(lam([o], lambda x: f(*put((b,)*n, 0, x)))))
        if case in ('literal', 'relay'):
            tail = g(lam([o], lambda x: f(*put((b,)*n, n-1, x))))
            return word(path or (), rs, tail)
        if case == 'blind':
            return g(rs[0])
        raise ValueError(case)
    return lam(slots(n, k), c)


def row(n, k, case, src, mode='mixed', path=None, cut=None):
    def run(b, g, p):
        y = supply(n, k, case, b)
        c = argument(n, k, case, b, g, path, cut)
        d = argument(n, k, case, b, lam([S], lambda h: b), path, cut)
        return place(n, k, y, c, d, src, mode)
    return read(run, 0)


def word_tests(n, k, case):
    st = slots(n, k)
    count = 0
    for r in range(k):
        for t in range(k):
            for path in permutations([i for i in range(k) if i != r], t):
                def run(b, g, p):
                    c = lam(st, lambda f, *hs: word(path, hs, g(hs[r])))
                    return supply(n, k, case, b)(c)
                check_row(read(run, 0), case == 'blind' and r == 0 and not path)
                count += 1
    return count


def controls():
    stat = Counter()
    for n, k in ((2, 2), (2, 3), (3, 3), (4, 4), (3, 5)):
        st = slots(n, k)
        ct = arrow(*st, o)
        yt = arrow(ct, o)
        assert [order(a) for a in (*st, ct, yt)] == [2]*len(st)+[3, 4]
        # One operation over two independent parameters at their original types.
        op = lam([yt, ct], lambda y, c: place(n, k, y, c, c, MAIN))
        assert order(op.ty) == 5

        def assembled(case):
            def run(b, g, p):
                return op(supply(n, k, case, b), argument(
                    n, k, case, b, g, tuple(reversed(range(k))) if case == 'relay' else ()))
            return read(run, 0)

        group = []
        for case in ('switch', 'return', 'literal', 'relay', 'blind'):
            stat['word tests'] += word_tests(n, k, case)
            check_row(row(n, k, case, ORIGINAL), True)
            if case == 'blind':
                direct = row(n, k, case, MAIN)
                check_row(direct, False)
                assert normal(direct) == normal(read(lambda b, g, p: g(K(b)), 0))
                stat['failed condition'] += 1
                continue
            src = n-1 if case == 'switch' else MAIN
            check_row(row(n, k, case, src), True)
            check_row(row(n, k, case, MAIN if src >= 0 else 0), False)
            check_row(assembled(case), True)
            stat['tagged'] += 1
            group.append(assembled(case))
        assert normal(pack(group)) == normal(J)
        stat['products'] += 1
        # The two uniform orders of unary evaluation lose different tests.
        check_row(row(n, k, 'switch', n-1, 'both'), False)
        check_row(row(n, k, 'return', MAIN, 'fresh'), False)
        stat['uniform losses'] += 2
        for i in range(k):
            check_row(row(n, k, 'switch', ORIGINAL, cut=i), False)
            stat['cuts'] += 1
        for t in range(k+1):
            for w in permutations(range(k), t):
                check_row(row(n, k, 'relay', MAIN, path=w), True)
                stat['ordered relays'] += 1
    assert stat == {'word tests': 2115, 'tagged': 20, 'failed condition': 5,
                    'products': 5, 'uniform losses': 10, 'cuts': 17, 'ordered relays': 428}
    print('many unaries', dict(stat))


def two(n, k, case, path, late, renewed, bad=False):
    """Both original callbacks use the same before prefix. Read both under g."""
    i = 0 if case == 'return' else n-1
    st = slots(n, k)

    def test(b, g, p):
        y = supply(n, k, case, b)
        off = lam([S], lambda h: b)

        def via(f, z, j=i):
            return f(*put((b,)*n, j, z))

        def stage(h, f, term):
            return word(path, h, term if late else via(f, term))

        def first(head, saved=None):
            def outer(f, *hs):
                def second(name):
                    def nested(r, *ts):
                        def echo(x):
                            return via(f, via(r, word(path, hs, word(path, ts, x)),
                                              (i+1) % n if bad else i))
                        return stage(ts, r, name(lam([o], echo)))
                    return lam(st, nested)
                v = second(head)
                a = y(v) if saved is None else inner(n, k, y, saved, v, second(off), MAIN)
                return stage(hs, f, a)
            return lam(st, outer)
        if not renewed:
            return y(first(g))
        # At the outer double call, its auxiliaries can use the original body.
        # The main occurrence alone uses the saved selector again.
        return y(lam(st, lambda *a: inner(n, k, y, a, first(g, a), first(off), MAIN)))
    return read(test, 0)


def renewals():
    stat = Counter()
    for n, k in ((2, 2), (2, 3), (3, 3), (4, 4)):
        for case in ('return', 'literal', 'relay'):
            if case == 'relay':
                paths = [w for t in range(k+1) for w in permutations(range(k), t)]
            else:
                paths = [(0,)] if case == 'return' else [()]
            for w, late in product(paths, (False, True)):
                for bad in (False, True):
                    orig = two(n, k, case, w, late, False, bad)
                    again = two(n, k, case, w, late, True, bad)
                    check_row(orig, not bad)
                    check_row(again, not bad)
                    assert normal(orig) == normal(again)
                    stat['late' if late else 'early', bad] += 1
    assert stat == {(w, b): 110 for w in ('early', 'late') for b in (False, True)}
    print('two visits, incorrect branch flag', dict(stat))


def mixed_tests():
    """A single y. Keep r but leave t fresh. Neither extreme passes the word test."""
    n, k = 2, 2
    st = slots(n, k)
    ct = arrow(*st, o)
    types = [arrow(ct, o), ct]
    saved = frozenset([0])
    op = lam(types, lambda y, c: place(n, k, y, c, c, MAIN, saved))
    assert order(op.ty) == 5

    def get(b, case):
        if case == 'loose':
            return lam([ct], lambda c: c(const(n, b), K(b), I))
        return supply(n, k, case, b)

    def agrees(case, keep):
        def hit(w, which):
            def test(b, g, p):
                def c(f, *hs):
                    if which == 'free':
                        x = p
                    elif which == 'early':
                        x = f(p, p)
                    elif which in (0, 1):
                        x = g(lam([o], lambda a: f(*put((b, b), which, a))))
                    else:
                        x = g(hs[which[0]])
                    return word(w, hs, x)
                return get(b, case)(lam(st, c))
            level = int(which in ('free', 'early'))
            return normal(read(test, level)) == normal(read(
                lambda b, g, p: p if level else g(I), level))
        for t in range(k+1):
            for path in permutations(range(k), t):
                short = tuple(v for v in path if v in keep)
                for i in keep.difference(path):
                    if hit(path, (i,)):
                        return False
                for probe in ('free', 'early', 0, 1):
                    if hit(path, probe) and not hit(short, probe):
                        return False
        return True

    cases = ('switch', 'return', 'literal', 'loose')
    good = []
    for keep in (frozenset(), saved, frozenset([1]), frozenset([0, 1])):
        if all(agrees(case, keep) for case in cases):
            good.append(keep)
    assert good == [saved]

    def run(case):
        def evaluate(b, g, p):
            c = (lam(st, lambda f, r, t: g(t)) if case == 'loose'
                 else argument(n, k, case, b, g))
            return op(get(b, case), c)
        return read(evaluate, 0)
    rows = list(map(run, cases))
    for t in rows:
        check_row(t, True)
    assert normal(pack(rows)) == normal(J)
    print('four supplies, unique retained subset', sorted(saved), 'product verified')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    joint()
    controls()
    renewals()
    mixed_tests()
