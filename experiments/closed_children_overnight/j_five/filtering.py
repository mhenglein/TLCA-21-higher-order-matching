"""Two slots at J, split and storage controls. Python 3.9+. See filtering.md."""
from collections import Counter
from itertools import product

from arms import direction
from bare import basic, const, proj, signs
from catalogue import BEFORE, INSIDE, catalogue, failures, moves, print_supply
from ray import node, value
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, Y, callback, left, read, right
from support import check_row, exact
from twoslots import D, H, evaluate, positive, profiles, trees


def put(v, i, x):
    return v[:i]+(x,)+v[i+1:]


def direct(y, ns, i):
    types = [basic(n) for n in ns]
    return lam([o]*ns[i], lambda *xs:
               y(lam(types, lambda *fs: fs[i](*xs))))


def channel(c, ns, i):
    def at_root(u, z):
        return c(*(const(n, u if k == i else z) for k, n in enumerate(ns)))
    return lam([o, o], at_root)


def filtered(y, ns, i, fs, e, backup):
    if ns[i] == 1:
        return fs[i]
    p = direct(y, ns, i)

    def apply(*xs):
        n = ns[i]

        def at_arm(k):
            alt = e(backup(k), xs[k])
            return p(*put((alt,)*n, k, xs[k]))
        return fs[i](*(at_arm(k) for k in range(n)))
    return lam([o]*ns[i], apply)


def split(y, ns, c, inactive, i, separate):
    """separate=None for the full formula, -1 for g only at M,
    and k for g only in restart k. Use inactive for the erased copy.
    """
    e = channel(inactive, ns, i)
    types = [basic(n) for n in ns]

    def go(*fs):
        def restart(k):
            arm = c if separate is None or separate == k else inactive
            return arm(*put(fs, i, proj(ns[i], k)))
        x = filtered(y, ns, i, fs, e, restart)
        main = c if separate in (None, -1) else inactive
        return main(*put(fs, i, x))
    return y(lam(types, go))


def keep(y, ns, saved, ghost, answer, mode):
    """Actual instance of the saved block. ghost = c for inside,
    c with g erased on a before input. answer hits on older inside rows.
    """
    def cross(i):
        def backup(k):
            if mode == 'old-callback':
                return ghost(*saved)
            return saved[1-i](*([answer]*ns[1-i]))
        return filtered(y, ns, i, saved, channel(ghost, ns, i), backup)
    return tuple(cross(i) for i in (0, 1))


def fresh(y, ns, old, fs, ghost, answer, cont, mode):
    """Print the unary parameters and their actual use."""
    def each(i):
        def backup(k):
            if mode == 'fresh-cross':
                return fs[1-i](*([answer]*ns[1-i]))
            return ghost(*fs)
        new = filtered(y, ns, i, fs, channel(ghost, ns, i), backup)
        n = ns[i]
        unary = [lam([o], lambda z: new(*([z]*n)))]
        for j in range(n):
            unary.append(lam([o], lambda z: new(*put((answer,)*n, j, z))))
        return unary

    def body(*us):
        def slot(i, start):
            def use(*xs):
                acc = old[i](*(us[start+j+1](x) for j, x in enumerate(xs)))
                return acc if mode == 'old-first' else us[start](acc)
            return lam([o]*ns[i], use)
        return cont(slot(0, 0), slot(1, ns[0]+1))
    holes = lam([S]*(2+sum(ns)), body)
    assert order(holes.ty) == 3
    return holes(*(each(0)+each(1)))


def stored(y, ns, c, ghost, answer, mode='ok'):
    types = [basic(n) for n in ns]

    def outer(*saved):
        old = keep(y, ns, saved, ghost, answer, mode)
        return y(lam(types, lambda *fs: fresh(y, ns, old, fs, ghost, answer, c, mode)))
    return y(lam(types, outer))


def table_check():
    stat = Counter()
    for a, y, code in catalogue():
        aw = frozenset(t for t in a if a[t])
        j, q = direction(y), direction(y, True)
        allowed = bool(j or not q)
        stat['accepted' if allowed else 'excluded'] += 1
        if failures(a):
            assert allowed
            stat['switch tables'] += 1
        for level, cbs, data in ((0, BEFORE, a), (1, INSIDE, y)):
            for t, rep in cbs.items():
                if not data[t]:
                    continue
                source = -1
                if not level:
                    root, used, early = signs(aw, t)
                    d = moves(aw, t)[0][0]
                    if root == 0 and j != d[0]:
                        source = d[0]-2
                    if allowed and used[0] and not early[0]:
                        if root is None:
                            assert j == d[0]
                        else:
                            assert root == 1 and q == d[0]

                def trial(b, g, p, action):
                    yy = print_supply(code, b)
                    c = callback(rep, b, g, p)
                    ghost = c if level else callback(rep, b, lam([S], lambda _: b), p)
                    if action == 'split':
                        return split(yy, (2, 1), c, ghost, 0, source if not level else None)
                    return stored(yy, (2, 1), c, ghost, p if level else b)
                for op in ('split', 'store'):
                    row = read(lambda b, g, p: trial(b, g, p, op), level)
                    ok = exact(row)
                    check_row(row, ok)
                    case = 'inside' if level else 'split off' if source >= 0 else 'remain'
                    if allowed and (op == 'split' or source == -1):
                        assert ok, (op, case, code, t)
                    stat[allowed, op, case, ok] += 1
    assert stat['accepted'] == 277 and stat['excluded'] == 8
    assert stat[True, 'split', 'split off', True] == 544
    assert stat[True, 'store', 'remain', True] == 3592
    assert stat[True, 'store', 'inside', True] == 2897
    assert stat[True, 'store', 'split off', False] == 544
    for action in ('split', 'store'):
        assert stat[False, action, 'remain', False] == 24
        assert stat[False, action, 'inside', False] == 16
    print('binary and unary, typed', dict(stat))


# First-order tables. Work with f first after permuting the slots.
# The value at f of either filter is constant on a nonpreferred
# arm. At r, projections survive when the second probe is present.
def merge(a, b, answer):
    if b in (D, H):
        return b
    if a in (D, H) or a == b:
        return a
    return answer


def vector(alpha, beta, j, second, answer, backup, variant='ok'):
    F, R = alpha
    f, r = beta
    if F not in (D, H, j):
        F = R if R in (D, H) else answer
    if f not in (D, H, j):
        f = backup
    if not second:
        if R > H:
            R = D
        if r > H:
            r = D
    if variant == 'old-first' and R <= H:
        r = R
    return merge(F, f, answer), merge(R, r, answer)


def ordinary(s, t, stats):
    group = trees(0, s, t)
    for profile in profiles(s, t):
        word, end = profile
        if end == H:  # all globals on the inside were darkened
            continue
        winners = [c for c in group if evaluate(c, profile)]
        if not winners:
            continue
        stats['profiles'] += 1
        losers = [c for c in group if not evaluate(c, profile)]
        enough = set()

        def sufficient(tests):
            if tests not in enough:
                # (H,D) excludes all other roots except constant p.
                assert (H, D) in tests
                assert not any(all(value(c, v) for v in tests) for c in losers)
                enough.add(tests)

        def prefix(i):
            return ((H, D),) + tuple((k, H) for k in word[:word.index(i)]) + ((i, D),)
        for j in range(2, 2+s):
            if end == D:
                old = prefix(j if j in word else word[-1])
                d = D
            else:
                old = ((H, D),) + tuple((k, H) for k in range(2, s+2)) + (end,)
                d = end[1]
            sufficient(old)
            for c in winners:
                if end == D:
                    k = next(i for i in word if c[1][i-2] == H)
                    need = prefix(k)
                else:
                    need = positive(c)
                sufficient(need)
                for alpha, beta in product(old, need):
                    assert value(c, beta)
                    z = vector(alpha, beta, j, bool(d) or t == 1, H, H)
                    assert z[0] in (D, H, j)
                    if z[1] not in (D, H, d):
                        z = (z[0], D)
                    assert value(c, z), (profile, alpha, beta, c, z)
                    stats['old and fresh'] += 1
                    if not value(c, vector(alpha, beta, j, True, H, H, 'old-first')):
                        stats['loss without outer fresh'] += 1


def reserved(s, t, stats):
    # A successful marked branch goes straight to g (k=D)
    # or uses r with index k first. The other erased arms
    # are b or r b ... b. Test every such tree, even without y.
    j = 2  # rename the first arms, preserving j
    zeros = (D,)*t
    empty = node(1, *zeros)
    for rest, early in product(product((D, empty), repeat=s-1), (False, True)):
        c0 = node(0, empty if early else D, *rest)
        shifts = positive(c0)
        for k in (range(2, t+2) if early else (D,)):
            arm = node(1, *put(zeros, k-2, H)) if early else H
            lifted = node(0, arm, *rest)
            v = positive(lifted)
            for quiet in ([k] if early else [D, *range(2, t+2)]):
                # quiet can be an unused projection after g. Test also
                # the minimal promise with the second slot dropped.
                delta = (j, quiet)
                for alpha, beta in [*((delta, b) for b in shifts),
                                    *product(shifts, v)]:
                    z = vector(alpha, beta, j, True, D, value(c0, beta))
                    assert z[0] in (D, H, j) and z[1] in (D, H, quiet)
                    assert value(c0, z), (c0, alpha, beta, z)
                    stats['new shifts'] += 1
                for c in trees(0, s, t):
                    if not early and c[1][0] not in (D, H):
                        continue
                    for alpha, beta in product(v+(delta,), positive(c)):
                        z = vector(alpha, beta, j, True, H, H)
                        if z[1] not in (D, H, k):
                            z = z[0], D
                        assert z[0] in (D, H, j) and value(c, z)
                        stats['existing returns'] += 1


def algebra():
    for s, t in ((1, 2), (2, 1), (2, 2), (2, 3), (3, 2)):
        stats = Counter()
        ordinary(s, t, stats)
        reserved(s, t, stats)
        print('arities', s, t, dict(stats))


def twice(y, ns, c, ghost, answer, mode='ok'):
    """Two activations using the same two saved functions.
    Give the existence witnesses for the inside auxiliaries.
    """
    types = [basic(n) for n in ns]
    lower = lam(types, lambda *fs: y(lam(types, lambda *xs: ghost(*fs, *xs))))

    def outer(*saved):
        old = keep(y, ns, saved, lower, answer, mode)

        def main(*written):
            off = lam(types, lambda *vs: ghost(*written, *vs))
            use = lam(types, lambda *vs: c(*written, *vs))
            return y(lam(types, lambda *vs: fresh(
                y, ns, old, vs, off, y(off), use, mode)))
        return y(lam(types, lambda *fs: fresh(
            y, ns, old, fs, lower, answer, lam(types, main), mode)))
    return y(lam(types, outer))


def double_case(ns, first, j, k, i, late, mode):
    """One forced change of direction under each of two occurrences."""
    s, t = ns[first], ns[1-first]
    types = [basic(n) for n in ns]
    cty = arrow(*types, o)
    big_c = arrow(*types, *types, o)
    yty = arrow(cty, o)
    if mode == 'original':
        term = lam([yty, big_c], lambda y, c:
                   y(lam(types, lambda *vs: y(lam(types, lambda *ws: c(*vs, *ws))))))
    else:
        term = lam([yty, big_c, big_c, o], lambda y, c, off, ans:
                   twice(y, ns, c, off, ans, mode))
    assert order(term.ty) == 5

    def test(b, g, p):
        def supply(c):
            def turn(d, r):
                args = (proj(s, d), r)
                return c(*(args[::-1] if first else args))
            return turn(j, lam([o]*t, lambda *xs: turn(k, const(t, xs[i]))))
        yy = lam([cty], supply)

        def use(slot, z):
            return slot(*put((b,)*t, i, z))

        def select(f, r, top):
            vs = put((b,)*s, j, top)
            return f(*put(vs, k, use(r, b)))

        def callback_at(head):
            def apply(*vs):
                f, r, l, u = [vs[x] for x in (first, 1-first, 2+first, 3-first)]
                if late:
                    leaf = head(lam([o], lambda x: use(r, use(u, x))))
                    return select(f, r, select(l, u, leaf))
                return select(f, r, use(r, select(l, u, use(u, head(I)))))
            return lam(2*types, apply)
        args = [yy, callback_at(g)]
        if mode != 'original':
            args += [callback_at(lam([S], lambda _: b)), b]
        return term(*args)
    return read(test, 0)


def double_checks():
    stats = Counter()
    for ns in ((2, 2), (2, 3), (3, 2), (4, 3)):
        for first in (0, 1):
            s, t = ns[first], ns[1-first]
            for j, i, late in product(range(s), range(t), range(2)):
                k = (j+1) % s
                for mode in ('original', 'ok'):
                    row = double_case(ns, first, j, k, i, late, mode)
                    check_row(row, True)
                    stats[first, late, mode] += 1
    print('two uses, one saved pair', sum(stats.values()), dict(stats))


def handful():
    """Test different obligations on a single printed operation."""
    def supplies(i, b, g):
        cases = [
            (lambda c: c(left, K(b)), lambda f, h: g(lam([o], lambda x: f(x, b)))),
            (lambda c: c(right, K(b)), lambda f, h: g(lam([o], lambda x: f(b, x)))),
            (lambda c: c(K(K(b)), I), lambda f, h: g(h)),
            (lambda c: c(left, K(c(right, I))),
             lambda f, h: h(g(lam([o], lambda x: f(b, x))))),
            (lambda c: c(left, lam([o], lambda x: c(right, K(x)))),
             lambda f, h: f(g(h), h(b))),
            (lambda c: c(left, K(c(right, K(b)))), lambda f, h: f(h(b), g(I)))]
        y, e = cases[i]
        return lam([C], y), lam([P, S], e)

    terms = [
        lam([Y, C], lambda y, c: y(c)),
        lam([Y, C, o], lambda y, c, a: stored(y, (2, 1), c, c, a)),
        lam([Y, C], lambda y, c: split(y, (2, 1), c, c, 0, None))]
    for k, term in enumerate(terms):
        assert order(term.ty) == 5
        rows = []
        for i in range(6):
            row = read(lambda b, g, p: term(*supplies(i, b, g), *([b] if k == 1 else [])), 0)
            check_row(row, True)
            rows.append(row)
        assert normal(pack(rows[:5])) == normal(J)
        assert normal(pack(rows)) == normal(J)
    print('joint examples', 18, 'rows and', 6, 'products')


def limits():
    for mode in ('ok', 'old-first', 'old-callback', 'fresh-cross'):
        def whole(b, g, p):
            y = lam([C], lambda c: c(left, K(c(right, K(b)))))
            c = lam([P, S], lambda f, h: f(h(b), p))
            return stored(y, (2, 1), c, c, p, mode)
        check_row(read(whole, 1), mode not in ('old-first', 'fresh-cross'))

        def reuse(b, g, p):
            y = lam([C], lambda c: c(left, K(c(right, I))))
            c0 = lam([P, S], lambda f, h: f(p, b))
            c1 = lam([P, S], lambda f, h: f(h(b), p))
            old = keep(y, (2, 1), (right, I), c0, p, mode)
            return y(lam([P, S], lambda *fs: fresh(y, (2, 1), old, fs, c1, p, c1, mode)))
        check_row(read(reuse, 1), mode != 'old-callback')

    def missing(b, g, p, k):
        y = lam([C], lambda c: c(K(K(b)), K(c(right, I))))
        c = lam([P, S], lambda f, h: h(g(lam([o], lambda x: f(b, x)))))
        if k == 0:
            return y(c)
        if k == 1:
            return stored(y, (2, 1), c, c, b)
        return split(y, (2, 1), c, c, 0, None)
    for k in range(3):
        check_row(read(lambda b, g, p: missing(b, g, p, k), 0), k == 0)
    print('variant controls', 11, 'typed rows, five expected losses')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    algebra()
    double_checks()
    handful()
    limits()
    table_check()
