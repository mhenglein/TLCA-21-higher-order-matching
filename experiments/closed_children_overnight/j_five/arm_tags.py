"""One branching slot and two unary slots. See arm_tags.md. Python 3.9+."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from asymmetric import (D, H, L, R, ID, INDEX, VALUES, callbacks, concrete,
                        get, value, SPECS)
from bare import const, proj
from filtering import put
from prefix_unaries import MAIN, ORIGINAL, slots, word
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import read
from support import check_row

ST = slots(2, 2)
CT = arrow(*ST, o)
YT = arrow(CT, o)
HIDDEN = ('X', L, R)
A = ('A', L, R)
TURN = ('T', L, R)
CHAINS = [('C', R, pair) for pair in product(range(2), repeat=2)]
PREFIX = ('P', R, L)
FAMILY = [s for s in SPECS if s[0] != 'A'] + [TURN] + CHAINS + [PREFIX]
DIRECTIONS = (L, R)
Q = tuple(a for a in VALUES if H not in a)


def apply(spec, t):
    tag, h, info = spec
    c, d = t
    if tag == 'T':
        u = H if get(c, (R, D, D)) else ID if get(d, (R, D, H)) else D
        return get(c, (L, u, D))
    if tag == 'X':  # change the unary used under g in A
        r = H if get(c, (L, ID, D)) else ID if get(d, (L, ID, H)) else D
        return get(c, (L, get(c, (R, r, D)), D))
    if tag == 'P':
        return get(c, (D, get(c, (R, ID, get(c, (L, ID, ID)))), D))
    if tag == 'C':
        first, other = info
        z = get(c, (R, ID, ID))
        w = get(c, (L, *put((D, D), other, z)))
        return get(c, (R, *put((D, D), first, w)))
    return value(spec, t)


def actual(spec, b):
    tag, h, info = spec
    z = K(b)
    left, right = proj(2, 0), proj(2, 1)
    if tag == 'T':
        return lam([CT], lambda c: c(left, lam([o], lambda x: c(right, z, K(x))), z))
    if tag == 'X':
        return lam([CT], lambda c: c(left, K(c(right, lam(
            [o], lambda x: c(left, I, K(x))), z)), z))
    if tag == 'P':
        return lam([CT], lambda c: c(const(2, b), K(
            c(right, I, K(c(left, I, I)))), z))
    if tag == 'C':
        a, i = info

        def body(c):
            end = c(right, I, I)
            aux = c(left, *put((z, z), i, K(end)))
            return c(right, *put((z, z), a, K(aux)))
        return lam([CT], body)
    return concrete(spec, b)


@lru_cache(None)
def trace(spec, u, v):
    """Normalize with distinct unary labels at every cut in each arm."""
    labels = [(i, d) for i in DIRECTIONS for d in range(len(v[i-2])+1)]

    def run(b, a, e, *ts):
        marks = dict(zip(labels, ts))

        def body(f, *r):
            args = []
            for i, seq, t in zip(DIRECTIONS, v, (a, e)):
                t = marks[i, len(seq)](t)
                for p in reversed(range(len(seq))):
                    t = marks[i, p](r[seq[p]](t))
                args.append(t)
            return word(u, r, f(*args))
        return actual(spec, b)(lam(ST, body))
    _, result = normal(lam([o]*3+[S]*len(labels), run))
    visits = []
    while result[1]:
        visits.append(labels[result[0]-3])
        result, = result[1]
    return tuple(visits), (D, L, R)[result[0]]


def words(ns):
    for j in range(len(ns)+1):
        yield from permutations(ns, j)


def shapes():
    for u in words((0, 1)):
        for v in product(words(tuple(i for i in range(2) if i not in u)), repeat=2):
            yield u, v


def at(u, f=D, v=(), hit=None):
    vec = tuple(H if i == hit else ID if i in u+v else D for i in range(2))
    return (f, *vec)


def stops(u, v):
    yield from (at(u[:t], hit=i) for t, i in enumerate(u))
    yield at(u, H)
    for i, seq in zip(DIRECTIONS, v):
        yield from (at(u, i, seq[:t], name) for t, name in enumerate(seq))


@lru_cache(None)
def profile(u, v):
    s = tuple(stops(u, v))
    return sum(x for a, x in INDEX.items() if any(
        all(w == D or w == z for w, z in zip(pos, a)) for pos in s))


def endpoint(u, i, v):
    return sum(x for a, x in INDEX.items() if a[0] == i and
               all(a[k+1] == ID for k in u+v))


def pos(u, v, live):
    t = profile(u, v)
    for i, hit, seq in zip(DIRECTIONS, live, v):
        if hit:
            t |= endpoint(u, i, seq)
    return t


def demands(v, visits):
    return tuple(s[:max((d+1 for h, d in visits if h == i), default=0)]
                 for i, s in zip(DIRECTIONS, v))


def save(u, v, visits):
    h = visits[0][0]
    depth = max(d for i, d in visits if i == h)
    earlier = visits[:visits.index((h, depth))]
    cut = demands(v, earlier)
    assert len(cut[h-2]) == depth
    return (at(u, h, cut[h-2]), *stops(u, cut))


@lru_cache(None)
def sufficient(spec, tests, before=False):
    failure = []
    for key in callbacks(before):
        t, d = key
        if before and not get(t, tests[0]):
            continue
        if not apply(spec, key) and all(get(d, a) for a in tests[int(before):]):
            failure.append(key)
    assert not failure, (spec, tests, before, failure[:1])


def prunings(v):
    choices = [list(product((s[:i] for i in range(len(s)+1)), (D, H))) for s in v]
    for cuts in product(*choices):
        yield tuple(zip(*cuts))


def shorten(v, live, visits):
    for i, (j, d) in enumerate(visits):
        if d == len(v[j-2]):
            assert live[j-2]
            return visits[:i], j
    raise AssertionError('No stop on a successful inside callback')


def repair(y, c, old, i, b, method):
    """Control requiring an answer from saved arm i at placement."""
    if method == 'last':
        return old[-1](b)
    if method == 'old':
        return c(proj(2, i), *old)
    assert method == 'replay'

    def body(f, *r):
        u = [lam([o], lambda z: cap(h(z))) for cap, h in zip(old, r)]
        return c(const(2, f(*(c(proj(2, j), *(u if i == j else r))
                              for j in range(2)))), *r)
    return y(lam(ST, body))


def methods(i):
    return 'last' if i == 1 else 'replay'


@lru_cache(None)
def guard(spec, cm, a, method):
    def run(b, g, p):
        c = callbacks(False)[cm, cm]
        cb = lam(ST, lambda *args: c(b, g, p, *args))
        old = tuple((K(b), K(p), I)[v] for v in a[1:])
        return repair(actual(spec, b), cb, old, a[0]-2, b, method)
    row = read(run, 1)
    verdict = normal(row) == normal(read(lambda b, g, p: p, 1))
    check_row(row, verdict)
    return verdict


def agreement(alpha, beta, h):
    """Only used after the disagreement alternatives have been checked."""
    a, b = alpha[0], beta[0]
    if b in (D, H):
        f = b
    elif a in (D, H) or a == b:
        f = a
    else:
        assert a == h or b == h
        f = H
    return (f, *(x if x != ID else y for y, x in zip(alpha[1:], beta[1:])))


def inspect_mix(spec, c, u, saved, fresh, h, counts, case):
    for alpha in saved:
        active = alpha[0]
        if active not in (D, H, h):
            method = methods(active-2)
            assert guard(spec, c, alpha, method), (spec, c, alpha, method)
            counts['guard', case, method] += 1
            if not get(c, alpha):
                counts['extra', case, method] += 1
            selected = (at(u, h), *stops(u, ((), ())))
        elif active == D:
            selected = (at(u), *(at(u[:t], hit=i) for t, i in enumerate(u)))
        else:
            selected = fresh
        sufficient(spec, selected)
        for beta in selected:
            if active == h and beta[0] not in (D, H, h):
                assert get(c, beta)
            q = agreement(alpha, beta, h)
            assert get(c, q) and q[0] in (D, H, h), (spec, c, alpha, beta, q)
            counts['cross', case] += 1


def inside(spec, u, v, visits, counts):
    h = visits[0][0]
    outside = save(u, v, visits)
    sufficient(spec, outside)
    for cut, live in prunings(v):
        c = pos(u, cut, live)
        assert (c, c) in callbacks(False)
        if not apply(spec, (c, c)):
            continue
        earlier, j = shorten(cut, live, visits)
        w = demands(cut, earlier)
        fresh = (at(u, j, cut[j-2]), *stops(u, w))
        assert all(get(c, beta) for beta in fresh)
        sufficient(spec, fresh)
        inspect_mix(spec, c, u, outside, fresh, h, counts, 'inside')
        counts['prunings'] += 1


def before(spec, u, v, counts):
    """Put one g at j, with a fresh x reached through the late unary word t."""
    cm = profile(u, v)
    for j, tail in zip(DIRECTIONS, v):
        for t in words(tuple(i for i in range(2) if i not in u+tail)):
            c0 = (cm | endpoint(u, j, tail+t), cm)
            assert c0 in callbacks(True)
            if not apply(spec, c0):
                continue
            full = put(v, j-2, tail+t)
            walk, dest = trace(spec, u, full)
            assert dest == j
            h = walk[0][0]
            assert (h, 0) == walk[0]
            assert (j, len(tail)) in walk
            quiet = at(u, j, tail+t)
            s = tuple(stops(u, demands(v, walk)))
            fresh = (quiet, *s)
            sufficient(spec, fresh, True)
            assert all(get(cm, a) for a in s)
            if h != j:
                route = walk[:walk.index((j, len(tail)))+1]
                observed = save(u, v, route)
            else:
                observed = fresh
            saved, *shifts = observed
            sufficient(spec, observed, True)
            if j == h:
                assert saved == quiet
            else:
                assert saved[0] == h
            for beta in s:
                x = agreement(saved, beta, h)
                assert get(cm, x) and x[0] in (D, H, h), (spec, c0, saved, beta)
                counts['inner shifts'] += 1
            # At an outer h stop the synthetic inside probe goes only up to
            # the last h cut, with b on other arms. No x is needed on h.
            if h == j:
                short = (at(u, j, tail), *stops(u, v))
            else:
                short = observed
            inspect_mix(spec, cm, u, shifts, short, h, counts, 'before')
            counts['before', h == j] += 1


def verify():
    counts = Counter()
    for spec in FAMILY:
        for u, v in shapes():
            visits, dest = trace(spec, u, v)
            if visits:
                assert visits[0][1] == 0
                inside(spec, u, v, visits, counts)
            before(spec, u, v, counts)
    assert counts['cross', 'inside'] == 17252 and counts['cross', 'before'] == 2127
    assert counts['prunings'] == 2356 and counts['inner shifts'] == 592
    assert counts['before', True] + counts['before', False] == 317
    assert counts['extra', 'inside', 'last'] + counts['extra', 'inside', 'replay'] == 20
    print(len(FAMILY), 'supplies', counts)


@lru_cache(None)
def failed(spec):
    return [key for key in callbacks(True) if not apply(spec, key)]


def primary(spec, key):
    c, d = key
    if not get(d, (H, ID, ID)):
        return MAIN
    # Test the probe on the holes of the first f, using c's dark copy.
    def query(i):
        m = sum(bit for (f, r, t), bit in INDEX.items()
                if get(d, (H if f in (H, i) else D, r, t)))
        assert (m, m) in callbacks(False)
        return apply(spec, (m, m))
    h, = [i for i in DIRECTIONS if query(i)]
    js = {a[0] for a in Q if get(c, a) and all(
        not get(x, a) or d & y != d for x, y in failed(spec))}
    j, = js
    assert j in DIRECTIONS
    return MAIN if j == h else j-2


def build(y, saved, fresh, main, test, side, b, old_method=None, repeat=None):
    big, *old = saved
    f, *rs = fresh

    def inner(i, z):
        j = 1-i
        if repeat is None:
            left = repair(y, test, old, i, b, old_method or methods(i))
        else:
            left = repeat
        right = side[j](proj(2, j), *rs)
        probe = y(lam(ST, lambda g, *a: test(
            const(2, g(*put((left, left), i, right))), *a)))
        return f(*put((probe, probe), i, z))

    def consume(u, l, r, a, d):
        x = lam([o, o], lambda z, t: u(big(l(z), r(t))))
        return main(x, a, d)
    c = lam([S]*5, consume)
    assert order(c.ty) == 3
    return c(lam([o], lambda z: f(z, z)),
             lam([o], lambda z: inner(0, z)), lam([o], lambda z: inner(1, z)),
             *(lam([o], lambda z: r(cap(z))) for cap, r in zip(old, rs)))


def use(y, saved, c, d, src, b, old_method=None, repeat=None):
    main = c if src == MAIN else d
    side = tuple(c if src == i else d for i in range(2))
    return y(lam(ST, lambda *v: build(y, saved, v, main, d, side, b,
                                       old_method, repeat)))


def double(y, c, d, src, b, old_method=None):
    if src == ORIGINAL:
        return y(c)
    return y(lam(ST, lambda *a: use(y, a, c, d, src, b, old_method)))


def typed():
    assert (order(CT), order(YT), order(J.ty)) == (3, 4, 4)
    assert order(lam([YT, CT, o], lambda y, c, b: double(y, c, c, MAIN, b)).ty) == 5
    tests = Counter()
    for spec in FAMILY:
        for is_before in (True, False):
            for key, term in callbacks(is_before).items():
                ok = bool(apply(spec, key))

                def run(src):
                    def row(b, g, p):
                        z = lam([S], lambda _: b)
                        c = lam(ST, lambda *v: term(b, g, p, *v))
                        d = lam(ST, lambda *v: term(b, z, p, *v))
                        return double(actual(spec, b), c, d, src, b)
                    return read(row, int(not is_before))

                check_row(run(ORIGINAL), ok)
                tests[is_before, 'initial', ok] += 1
                if ok:
                    src = primary(spec, key) if is_before else MAIN
                    check_row(run(src), True)
                    tests[is_before, 'double', src] += 1
    assert tests[True, 'initial', True] == 1144 and tests[False, 'initial', True] == 477
    assert tests[True, 'double', MAIN] == 1113
    print('typed', tests)


def renewal(spec, edit, copies=2):
    """Use a single saved block again. Under g compose both transmitted maps."""
    tag, h, info = spec

    def run(b, g, p):
        y = actual(spec, b)
        erase = lam([S], lambda _: b)

        def suffix(top, env, cap, saved):
            if not env:
                return top(cap)

            def cont(next_g, use_saved, f, r, t):
                def step(hh):
                    return suffix(next_g, env-1, hh, use_saved)

                def attach(m):
                    return step(lam([o], lambda x: cap(m(x))))
                if tag == 'C':
                    first, other = info
                    v = r, t
                    return f(v[other](b), v[first](step(cap)))
                if tag == 'T':
                    return f(attach(r), t(b))
                if tag == 'P':
                    return r(f(b, step(cap)))
                if tag == 'B':
                    return r(attach(lam([o], lambda x: f(x, b))))
                if h == R:
                    return attach(lam([o], lambda x: f(b, x)))
                return attach(r)

            if saved is None:
                return y(lam(ST, lambda *v: cont(top, None, *v)))

            def apply_at(big):
                c = lam(ST, lambda *v: cont(top, big, *v))
                d = lam(ST, lambda *v: cont(erase, None, *v))
                return use(y, big, c, d, MAIN, b, repeat=y(d) if saved else None)
            return apply_at(saved) if saved else y(lam(ST, lambda *v: apply_at(v)))
        return suffix(g, copies, I, () if edit else None)
    return read(run, 0)


def repeated():
    total = 0
    styles = [TURN, PREFIX, *CHAINS, ('B', L, D), ('V', R, (D, D)), ('V', D, (ID, D))]
    for copies in (2, 3):
        group = []
        for spec in styles:
            raw = renewal(spec, False, copies)
            out = renewal(spec, True, copies)
            for test in (raw, out):
                check_row(test, True)
            group.append(out)
            assert normal(raw) == normal(out)
            total += 1
        assert normal(pack(group)) == normal(J)
    print(total, 'renewals and two products')


def limits():
    # A common tree can be cut early. The saved arm alone then gives b.
    cut = pos((), ((), ()), (D, H))
    seq = ((1,), (0,))
    chain = ('C', R, (0, 1))
    marks, end = trace(chain, (), seq)
    old = (L, D, H)
    assert old in save((), seq, marks)
    assert apply(chain, (cut, cut))
    assert not guard(chain, cut, old, 'old')
    assert guard(chain, cut, old, 'replay')
    # The converse failure. The new stop is visited only under g.
    raw = profile((), ((), (1,)))
    assert not guard(TURN, raw, (R, D, H), 'replay')
    assert guard(TURN, raw, (R, D, H), 'last')

    for spec, j in ((A, 1), (HIDDEN, 0)):
        # With only the alternative live, every selected old guard loses x.
        def run(src, method):
            def make(b, g, p):
                def one(z):
                    return lam(ST, lambda f, r, t: f(r(t(b)), z((r, t)[j])))
                return double(actual(spec, b), one(g), one(lam([S], lambda _: b)),
                              src, b, method)
            return read(make, 0)
        check_row(run(ORIGINAL, None), True)
        marks, end = trace(spec, (), ((0, 1), (j,)))
        assert (marks, end) == (((L, 0), (R, 0), (L, 0), (L, 1), (R, 1)), R)
        for method in ('last', 'replay', 'old'):
            check_row(run(1, method), False)
        if spec == A:
            assert normal(run(1, 'last'))[1] == (1, ((1, ((3, ()),)),))
    print('checked both guard losses and six losses after a switch')


if __name__ == '__main__':
    assert (len(callbacks(True)), len(callbacks(False))) == (344, 150)
    verify()
    typed()
    repeated()
    limits()
