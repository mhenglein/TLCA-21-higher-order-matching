"""Checks for asymmetric choices at the first disagreement. See asymmetric.md."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from bare import const, proj
from filtering import put
from prefix_unaries import MAIN, ORIGINAL, slots, supply, argument, word, row
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import read
from support import check_row

D, H, L, R = range(4)
ID = 2
VALUES = tuple(product(range(4), range(3), range(3)))
INDEX = {a: 1 << i for i, a in enumerate(VALUES)}
ALL = sum(INDEX.values())
NONE = (D, D, D)
WIDTH = (2, 1, 1)


def get(t, a):
    return int(bool(t & INDEX[a]))


def shift(a):
    return tuple(D if x == H else x for x in a)


def column(i, v):
    return sum(x for a, x in INDEX.items() if a[i] == v)


@lru_cache(None)
def callbacks(before, left=(0, 1, 2)):
    """Reduce repeated reads along each path, even across g."""
    tables = {(0, 0): lambda b, g, p, f, r, t: b}
    if before:
        for (u, _), c in callbacks(False, left).items():
            mask = sum(x for a, x in INDEX.items() if get(u, shift(a)))
            tables.setdefault((mask, 0), lambda b, g, p, *h, c=c:
                              g(lam([o], lambda x: c(b, g, x, *h))))
    else:
        tables[ALL, ALL] = lambda b, g, p, *h: p
    for i in left:
        rest = callbacks(before, tuple(j for j in left if j != i))
        hit = column(i, H)
        masks = [column(i, j+2) for j in range(WIDTH[i])]
        for cs in product(rest, repeat=WIDTH[i]):
            key = tuple(hit | sum(m & c[k] for m, c in zip(masks, cs)) for k in (0, 1))
            if key not in tables:
                args = tuple(rest[c] for c in cs)
                tables[key] = lambda b, g, p, *h, args=args, i=i: h[i](*(
                    fn(b, g, p, *h) for fn in args))
    return tables


# A: switch, B: unary then a literal vector, V: a literal vector.
SPECS = ([('A', i, j) for i, j in ((L, R), (R, L))]
         + [('B', i, t) for i in (D, L, R) for t in (D, ID)]
         + [('V', i, (r, t)) for i in (D, L, R) for r, t in product((D, ID), repeat=2)])


def value(spec, table):
    case, i, j = spec
    c, d = table
    if case == 'V':
        return get(c, (i, *j))
    if case == 'B':
        return get(c, (D, get(c, (i, ID, j)), D))
    t = H if get(c, (i, ID, D)) else ID if get(d, (i, ID, H)) else D
    return get(c, (i, get(c, (j, D, t)), D))


def literal(n, a, b):
    return const(n, b) if a == D else proj(n, a-2)


def concrete(spec, b):
    case, i, j = spec
    ct = arrow(*slots(2, 2), o)
    f = literal(2, i, b)
    miss = K(b)
    h = {ID: I, D: miss}
    if case == 'V':
        return lam([ct], lambda c: c(f, *map(h.get, j)))
    if case == 'B':
        return lam([ct], lambda c: c(const(2, b), K(c(f, I, h[j])), miss))
    return lam([ct], lambda c: c(f, K(c(proj(2, j-2), miss, lam(
        [o], lambda x: c(f, I, K(x))))), miss))


FH, UH = (H, D, D), (D, H, D)


def moves(spec):
    case, i, j = spec
    if case == 'V':
        return ((i, *j), ()),
    if case == 'B':
        return (NONE, ()), ((i, ID, j), (UH,))
    start = ((i, D, D), ())
    left = ((i, ID, D), (FH, (i, H, D), (j, D, H)))
    right = ((j, D, D), (FH, (i, H, D)))
    transmit = ((j, D, ID), (FH, (i, H, D), (i, ID, H)))
    return start, left, right, transmit


def route(spec, table):
    case = spec[0]
    rules = moves(spec)
    c, d = table
    k = next(i for i, (q, sh) in enumerate(rules)
             if get(c, q) and all(get(d, a) for a in sh))
    redirect = case == 'A' and k >= 2
    return rules[1 if redirect else k], rules[k], spec[2]-2 if redirect else MAIN, k


def body(n, k, y, saved, fresh, main, side, b, drop=False):
    big, *old, last = saved
    f, *rs, t = fresh
    us = [lam([o], lambda z: f(*([z]*n)))]
    for i in range(n):
        def v(z):
            def off(j):
                if j == i:
                    return z
                z0 = b if drop else last(b)
                return y(lam(slots(n, k), lambda h, *qs: h(*put(
                    (z0,)*n, i, side[j](proj(n, j), *rs, t)))))
            return f(*map(off, range(n)))
        us.append(lam([o], v))

    def consume(u, *more):
        vs = more[:n]
        parts = more[n:]
        x = lam([o]*n, lambda *aa: u(big(*(v(a) for v, a in zip(vs, aa)))))
        ready = [lam([o], lambda z: a(r(z))) for a, r in zip(old, parts)]
        return main(x, *ready, parts[-1])
    op = lam([S]*(1+n+k), consume)
    assert order(op.ty) == 3
    return op(*us, *rs, t)


def inner(n, k, y, saved, active, dark, src, b, drop=False):
    main = active if src == MAIN else dark
    side = tuple(active if j == src else dark for j in range(n))
    return y(lam(slots(n, k), lambda *h: body(n, k, y, saved, h, main, side, b, drop)))


def place(n, k, y, active, dark, src, b, drop=False):
    if src == ORIGINAL:
        return y(active)
    return y(lam(slots(n, k), lambda *a: inner(n, k, y, a, active, dark, src, b, drop)))


def try_all():
    stats = Counter()
    auth = Counter()
    for spec in SPECS:
        case = spec[0]
        for is_before in (False, True):
            for key, term in callbacks(is_before).items():
                ok = bool(value(spec, key))
                stats[case, is_before, ok] += 1
                def example(b, g, p):
                    return concrete(spec, b)(lam(slots(2, 2), lambda *x: term(b, g, p, *x)))
                check_row(read(example, int(not is_before)), ok)
                if not ok:
                    continue
                src, k = MAIN, -1
                if is_before:
                    old, new, src, k = route(spec, key)
                auth[case, k] += 1

                def run(b, g, p):
                    c = lam(slots(2, 2), lambda *x: term(b, g, p, *x))
                    d = lam(slots(2, 2), lambda *x: term(b, lam([S], lambda _: b), p, *x))
                    return place(2, 2, concrete(spec, b), c, d, src, b)
                check_row(read(run, int(not is_before)), True)
    assert sum(stats.values()) == 9880
    assert sum(auth.values()) == 1308 and auth['A', 2]+auth['A', 3] == 18
    print('calls',dict(stats), 'routes',dict(auth))


def sufficient(spec, pos, quiet=None):
    before = quiet is not None
    for (c, d) in callbacks(before):
        if before and not get(c, quiet):
            continue
        if all(get(d, a) for a in pos):
            assert value(spec, (c, d)), (spec, pos, quiet, c, d)


def combine(spec, c, saved, fresh):
    big, old, last = saved
    f, r, t = fresh
    if f in (D, H):
        x = f
    elif big in (D, H) or big == f:
        x = big
    else:
        assert spec[0] == 'A'
        x = get(c, fresh) if big == spec[1] else last
        assert x in (D, H)
    return (x, r if old == ID else old, t)


def compare():
    """Check sufficient lists, placement shifts, and possible new tests on reuse."""
    counts = Counter()
    for spec in SPECS:
        case, i, j = spec
        inside = [d for c, d in callbacks(False) if value(spec, (c, d))]
        rules = moves(spec)
        for delta, stops in rules:
            sufficient(spec, stops, delta)
            counts['before menus'] += 1
            # Other assignments in this menu may be demanded again on a different callback.
            v = (delta, *stops)
            sufficient(spec, v)
        def check(c, alpha, base, label):
            beta = base
            if case == 'A':
                beta = (((i, D, D),) if alpha != (i, ID, D) else
                        tuple(a for a in VALUES if get(c, a)))
            for z in beta:
                q = combine(spec, c, alpha, z)
                assert get(c, q) and q[0] in (H, D, base[0][0]), (spec, c, alpha, z, q, base)
                counts[label] += 1

        if case == 'A':
            sufficient(spec, ((i, D, D),))
        for key in callbacks(True):
            if not value(spec, key):
                continue
            old, new, src, k = route(spec, key)
            delta, stops = old
            base = (delta, *stops)
            for a in stops:
                check(key[1], a, base, 'outer')
            for z in new[1]:
                q = combine(spec, key[1], delta, z)
                assert get(key[1], q) and q[0] in (H, D, delta[0])
                counts['fresh'] += 1
            if src == MAIN:
                assert combine(spec, key[1], delta, new[0]) == delta

        for delta, stops in rules[:2 if case == 'A' else len(rules)]:
            for c in inside:
                # The short before choices guarantee this positive on a compatible pruning.
                if not stops and case != 'V' and not get(c, delta):
                    continue
                base = (delta, *stops)
                for a in base:
                    check(c, a, base, 'reuse')
    assert counts == {'before menus': 32, 'outer': 240, 'fresh': 152, 'reuse': 1548}
    print('tests',dict(counts))


def obstruct():
    """The three old obligations satisfy the no-common-hit relation."""
    bits = tuple(product((0, 1), repeat=3))[:-1]
    def related(col):
        return all(tuple((f if f < 2 else x[f-2][i])
                         for i, f in enumerate(col)) in bits
                   for x in product(bits, repeat=max(0, max(col)-1)))

    a = ((L, D, D), (L, ID, H), H)          # alpha, beta, z
    b = ((D, H, D), (D, ID, D), D)
    c = ((D, ID, D), (D, ID, D), H)
    for col in zip(a[0]+a[1]+(a[2],), b[0]+b[1]+(b[2],), c[0]+c[1]+(c[2],)):
        assert related(col)
    # Y_C hits. At the inner calls of A and B, these columns are related.
    for col in ((R, L, D), (D, ID, ID), (L, D, D), (D, D, D)):
        assert related(col)
    for last in range(3):
        assert related((last, D, D))
    # Hence the two inner answers cannot both hit. Now check the outer columns.
    for u, v in product(range(2), repeat=2):
        assert related((u, v, ID)) == (not (u and v))

    def ab(b, g, p, case):
        def e(f, r, t):
            return f(r(t(b)), b) if case == 'switch' else r(b)
        return e(const(2, p if case == 'switch' else b),
                 K(p if case == 'return' else b), I)
    for case in ('switch', 'return'):
        check_row(read(lambda b, g, p: ab(b, g, p, case), 1), True)
    assert tuple(q[2] for q in (a, b, c)) == (H, D, H)
    assert tuple(q[0][1] if q[0][1] != ID else q[2] for q in (a, b, c)) == (D, H, H)
    print('three-way obstruction and all three pair controls passed')


def again(n, k, case, rev, bad=False, keep=True):
    st = slots(n, k)
    def run(b, g, p):
        y = supply(n, k, case, b)
        erase = lam([S], lambda v: b)

        def stage(src, old, h, place):
            f, *rs, t = h
            def via(f, z, flip=False):
                i = n-1 if case == 'literal' else 0
                return f(*put((b,)*n, (i+int(flip)) % n, z))
            def echo(x):
                for a in reversed(old+(h,)):
                    v, *ss, w = a
                    x = word(rev, ss, x)
                    if case != 'blind':
                        x = via(v, x, bad and a is h)
                    elif bad and a is h:
                        x = w(x)
                return x
            inside = place if place is not None else src(lam([o], echo))
            if case == 'switch':
                z = put((b,)*n, n-1, t(b))
                return f(*put(z, 0, word(rev, rs, inside)))
            return word(rev, rs, inside) if case == 'return' else inside

        def first(head, saved=None):
            def outer(*h):
                def second(name):
                    return lam(st, lambda *x: stage(name, (h,), x, None))
                sub = (inner(n, k, y, saved, second(head), second(erase), MAIN, b)
                       if saved is not None else y(second(head)))
                return stage(head, (), h, sub)
            return lam(st, outer)
        if not keep:
            return y(first(g))
        return y(lam(st, lambda *v: inner(n, k, y, v, first(g, v), first(erase), MAIN, b)))
    return read(run, 0)


def typed():
    totals = Counter()
    for n, k in ((2, 2), (2, 3), (3, 4), (4, 5)):
        ct = arrow(*slots(n, k), o)
        yt = arrow(ct, o)
        assert [order(a) for a in (*slots(n, k), ct, yt)] == [2]*(1+k)+[3, 4]
        op = lam([yt, ct, o], lambda y, c, b: place(n, k, y, c, c, MAIN, b))
        assert order(op.ty) == 5
        group = []
        for case in ('switch', 'return', 'blind', 'literal'):
            def sample(b, g, p, src=None, drop=False):
                y = supply(n, k, case, b)
                c = argument(n, k, case, b, g)
                d = argument(n, k, case, b, lam([S], lambda _: b))
                return op(y, c, b) if src is None else place(n, k, y, c, d, src, b, drop)
            group.append(read(sample, 0))
            check_row(group[-1], True)
            src = n-1 if case == 'switch' else MAIN
            for selected in (src, MAIN if src >= 0 else n-1):
                check_row(read(lambda b, g, p: sample(b, g, p, selected), 0), selected == src)
                totals['routing'] += 1
            if case == 'switch':
                check_row(read(lambda b, g, p: sample(b, g, p, src, True), 0), False)
                totals['dropped guard'] += 1
            for path in permutations(range(1, k-1)) if case == 'switch' else [()]:
                seq = (0, *path) if case != 'literal' else ()
                for wrong in (False, True):
                    a = again(n, k, case, seq, wrong, False)
                    c = again(n, k, case, seq, wrong)
                    check_row(a, not wrong)
                    check_row(c, not wrong)
                    assert normal(a) == normal(c)
                    totals['renewal', wrong] += 1
        assert normal(pack(group)) == normal(J)
        totals['products'] += 1
    for case in ('switch', 'return', 'blind'):
        src = 1 if case == 'switch' else MAIN
        check_row(row(2, 2, case, src, 'mixed'), case != 'blind')
        check_row(row(2, 2, case, src, 'both'), case != 'switch')
        check_row(row(2, 2, case, src, 'fresh'), case != 'return')
    assert totals == {'routing': 32, 'dropped guard': 4, ('renewal', False): 22,
                      ('renewal', True): 22, 'products': 4}
    print('typed',dict(totals))


if __name__ == '__main__':
    assert (len(callbacks(False)), len(callbacks(True))) == (150, 344)
    obstruct()
    compare()
    typed()
    try_all()
