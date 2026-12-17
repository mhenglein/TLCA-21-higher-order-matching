"""Using the probe only off the diagonal. See diagonal.md. Python 3.9+."""
from collections import Counter
from itertools import product

from arms import direction
from bare import basic, const, proj, signs
from catalogue import BEFORE, INSIDE, catalogue, moves, print_supply
from filtering import direct, put
from older import trim
from ray import node, value
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, Y, callback, left, read, right
from support import check_row
from twoslots import D, H, evaluate, positive, profiles, trees

# 0 is miss, 1 is hit, i+2 is projection i (zero-based).
MAIN = (-1, -1)


def formula(y, ns, saved, fresh, answer, backup, main, literal=MAIN, mode='full'):
    """One fresh call's body. Only unary parameters cross from fresh slots."""
    guards = []
    for slot, n in enumerate(ns):
        other = 1-slot
        f, old = fresh[slot], saved[other]
        query = direct(y, ns, slot)
        rescue = old(*([answer]*ns[other]))

        def row(i):
            def decision(k, z):
                if k == i:
                    return z
                w = backup(slot, k)
                if mode == 'no-old':
                    return w
                if mode == 'no-new':
                    return rescue
                return query(*put((rescue,)*n, i, w))
            return lam([o], lambda z: f(*(decision(k, z) for k in range(n))))
        if literal[0] == slot:
            j = literal[1]
            guards.append(lam([o], lambda z: f(*(z if k == j else backup(slot, k)
                                                for k in range(n)))))
        else:
            guards.append(lam([o], lambda z: f(*([z]*n))))
            guards.extend(row(i) for i in range(n))

    def use(*params):
        def entry(slot, base):
            n = ns[slot]

            def implement(*xs):
                if literal[0] == slot:
                    j = literal[1]
                    stop = saved[1-slot](*([answer]*ns[1-slot]))
                    args = put((stop,)*n, j, xs[j])
                else:
                    args = tuple(params[base+i+1](v) for i, v in enumerate(xs))
                return params[base](saved[slot](*args))
            return lam([o]*n, implement)
        return main(entry(0, 0), entry(1, 1 if literal[0] == 0 else ns[0]+1))
    body = lam([S]*len(guards), use)
    assert order(body.ty) == 3
    return body(*guards)


def double(y, ns, active, erased, answer, source, literal=MAIN, mode='full'):
    """Place a record or route g to a particular alternative."""
    slots = list(map(basic, ns))

    def outer(*saved):
        def inner(*fresh):
            def backup(i, k):
                term = active if source == (i, k) else erased
                return term(*put(fresh, i, proj(ns[i], k)))
            main = active if source == MAIN else erased
            return formula(y, ns, saved, fresh, answer, backup, main, literal, mode)
        return y(lam(slots, inner))
    return y(lam(slots, outer))


def typed():
    stats = Counter()
    for a, y, code in catalogue():
        win = frozenset(t for t in BEFORE if a[t])
        p = direction(y)
        missing = not p and direction(y, True)
        if missing:
            stats['no direct'] += 1
        for level, cbs, data in ((0, BEFORE, a), (1, INSIDE, y)):
            for t, rep in cbs.items():
                if not data[t]:
                    continue
                src = MAIN
                if not level:
                    root = signs(win, t)[0]
                    k = trim(t, moves(win, t)[0][0])[0]
                    if root == 0 and k != p:
                        assert p
                        src = (0, k-2)

                def run(b, g, pin, literal=MAIN):
                    supply = print_supply(code, b)
                    c = callback(rep, b, g, pin)
                    dark = c if level else callback(rep, b, lam([S], lambda h: b), b)
                    return double(supply, (2, 1), c, dark, pin,
                                  src if literal == MAIN else MAIN, literal)
                check_row(read(run, level), True)
                stats['inside' if level else 'main' if src == MAIN else 'alternative'] += 1
                stats['no direct tests'] += int(bool(missing))
                if src != MAIN:
                    check_row(read(lambda b, g, p: run(b, g, p, src), 0), True)
                    stats['literal'] += 1
    print('typed', dict(stats))
    assert stats == {'main': 3636, 'alternative': 544, 'inside': 2929,
                     'literal': 544, 'no direct': 8, 'no direct tests': 76}


# The following checks use first-order tables. Rename the first head of the
# reduced callback to slot zero. A literal, if used, can be in either slot.
def combine(alpha, beta, firsts, literal, ans, w):
    def one(slot):
        a, b = alpha[slot], beta[slot]
        other = alpha[1-slot]
        rescue = other if other < 2 else ans
        if b < 2:
            return b
        if slot == literal[0]:
            if b != literal[1]:
                return w
            return a if a < 2 or a == b else rescue
        if a < 2 or a == b:
            return a
        assert firsts[slot] or slot == 1
        if not firsts[slot]:
            return D
        return w if firsts[slot] == a else rescue
    return one(0), one(1)


def prefix(word, i):
    return ((H, D),) + tuple((l, H) for l in word[:word.index(i)]) + ((i, D),)


def full(word, end):
    return ((H, D),) + tuple((l, H) for l in word) + (end,)


def actual(t, word, end):
    for i in word:
        if t[1][i-2] == H:
            return prefix(word, i)
    assert isinstance(end, tuple)
    return full(word, end)


def common(word, end, j):
    if end == D:
        return prefix(word, j if j in word else word[-1])
    return full(word, end)


def needed(alpha, j, fallback, use_probe):
    if use_probe and alpha[0] != j:
        return ((H, D), (j, D))
    return fallback


def inside(s, t, stats):
    ts = trees(0, s, t)
    substitutions = [MAIN]+[(0, i) for i in range(2, s+2)]+[(1, k) for k in range(2, t+2)]
    for word, end in profiles(s, t):
        if not word or end == H:
            continue
        profile = word, end
        yes = [u for u in ts if evaluate(u, profile)]
        no = [u for u in ts if not evaluate(u, profile)]
        seen = set()

        def sufficient(vs):
            if vs not in seen:
                seen.add(vs)
                # The first test excludes every other root except constant p.
                assert (H, D) in vs
                assert not any(all(value(u, x) for x in vs) for u in no)
                stats['sufficient'] += 1

        for literal in substitutions:
            first = word[0]
            j = first if literal[0] != 0 else literal[1]
            k = end[1] if end else D
            vs = common(word, end, j)
            sufficient(vs)
            for c in yes:
                fresh = actual(c, word, end)
                sufficient(fresh)
                assert all(value(c, v) for v in fresh)
                for a in vs:
                    bs = needed(a, j, fresh, literal[0] != 0)
                    sufficient(bs)
                    for b in bs:
                        # Vary the probe at the second slot. In particular it can miss.
                        # A mismatch never needs it in this check.
                        now = value(c, b)
                        x = combine(a, b, (first, D), literal, H, now)
                        assert value(c, x) and x[0] in (D, H, j)
                        assert x[1] in (D, H, k) or x[0] == H
                        if x[0] == H:
                            assert value(c, (H, D))
                        stats['ordinary'] += 1
                        stats['artificial'] += int(not now)


def reserved(s, t, stats):
    # Standard and first-slot literal, both with j renamed 2.
    j = 2
    empty = node(1, *([D]*t))
    for extra, early in product(product((D, empty), repeat=s-1), (False, True)):
        erased = node(0, empty if early else D, *extra)
        shifts = positive(erased)
        for k in range(2, t+2) if early else [D]:
            first = node(1, *put((D,)*t, k-2, H)) if early else H
            v = positive(node(0, first, *extra))
            for quiet in [k] if early else [D, *range(2, t+2)]:
                delta = (j, quiet)
                for lit in (MAIN, (0, j)):
                    for a in (delta, *shifts):
                        fresh = shifts if a == delta else needed(a, j, v, lit == MAIN)
                        for b in fresh:
                            x = combine(a, b, (j, D), lit, D, value(erased, b))
                            assert value(erased, x)
                            assert x[0] in (H, j) and x[1] in (D, H, quiet)
                            stats['new shifts'] += 1
                    for c in trees(0, s, t):
                        arm = c[1][j-2]
                        if not early and arm not in (H, D):
                            continue
                        # Only tests at the second direction k can be needed
                        # at the j-th arm. Off j only H,D are needed there.
                        bs = [b for b in positive(c) if b[1] < 2 or b == (j, k)]
                        for a in (*v, delta):
                            for b in needed(a, j, bs, lit == MAIN):
                                x = combine(a, b, (j, D), lit, H, value(c, b))
                                p = x if x[0] != H else (H, D)
                                assert p[0] in (H, j) and p[1] in (D, H, k)
                                assert value(c, p), (a, b, p, c)
                                stats['reserved'] += 1


def algebra():
    stats = Counter()
    for s, t in ((1, 2), (2, 1), (2, 2), (3, 2), (2, 3)):
        inside(s, t, stats)
        reserved(s, t, stats)
    print('pairs', dict(stats))

    assert stats == {'sufficient': 380, 'ordinary': 641136, 'artificial': 50748,
                     'new shifts': 860, 'reserved': 104891}


def twice(y, ns, cb, dark, answer):
    """Two fresh visits, one saved pair. Use existence witnesses for the
    auxiliary inside terms. The second visit can read both earlier slots.
    """
    types = [basic(n) for n in ns]

    def visit(saved, aux, main, a):
        def go(*fresh):
            def backup(i, k):
                return aux(*put(fresh, i, proj(ns[i], k)))
            return formula(y, ns, saved, fresh, a, backup, main)
        return y(lam(types, go))

    def outer(*saved):
        def use(*written):
            low = lam(types, lambda *vs: dark(*written, *vs))
            high = lam(types, lambda *vs: cb(*written, *vs))
            return visit(saved, low, high, y(low))
        aux = lam(types, lambda *vs: y(lam(types, lambda *ws: dark(*vs, *ws))))
        return visit(saved, aux, lam(types, use), answer)
    return y(lam(types, outer))


def repeated(ns, first, j, k, i, early, convert):
    s, t = ns[first], ns[1-first]
    types = [basic(n) for n in ns]
    cty, big = arrow(*types, o), arrow(*(2*types), o)
    yty = arrow(cty, o)
    if convert:
        term = lam([yty, big, big, o], lambda y, c, d, a: twice(y, ns, c, d, a))
    else:
        term = lam([yty, big], lambda y, c:
                   y(lam(types, lambda *vs: y(lam(types, lambda *ws: c(*vs, *ws))))))
    assert order(term.ty) == 5

    def test(b, g, p):
        def supply(c):
            def turn(d, r):
                args = (proj(s, d), r)
                return c(*(args[::-1] if first else args))
            return turn(j, lam([o]*t, lambda *xs: turn(k, const(t, xs[i]))))

        def use(slot, z):
            return slot(*put((b,)*t, i, z))

        def select(f, r, top):
            return f(*put(put((b,)*s, j, top), k, use(r, b)))

        def callback_at(head):
            def apply(*vs):
                f, r, l, u = [vs[x] for x in (first, 1-first, 2+first, 3-first)]
                if early:
                    return select(f, r, use(r, select(l, u, use(u, head(I)))))
                leaf = head(lam([o], lambda x: use(r, use(u, x))))
                return select(f, r, select(l, u, leaf))
            return lam(2*types, apply)

        args = [lam([cty], supply), callback_at(g)]
        if convert:
            args += [callback_at(lam([S], lambda _: b)), b]
        return term(*args)
    return read(test, 0)


def reuse():
    n = 0
    for ns in ((2, 2), (2, 3), (3, 2), (4, 3)):
        for first in (0, 1):
            s, t = ns[first], ns[1-first]
            for j, i, early in product(range(s), range(t), range(2)):
                for convert in (False, True):
                    check_row(repeated(ns, first, j, (j+1) % s, i, early, convert), True)
                    n += 1
    assert n == 224
    print('two visits', n)


def controls():
    # One printed order-five term. Each row supplies different values.
    op = lam([Y, C, C, o], lambda y, c, d, a: double(y, (2, 1), c, d, a, MAIN))
    assert order(op.ty) == 5

    def one(b, g, p):
        y = lam([C], lambda c: c(K(K(b)), K(c(right, I))))
        def cb(h):
            return lam([P, S], lambda f, r: r(h(lam([o], lambda x: f(b, x)))))
        return op(y, cb(g), cb(lam([S], lambda _: b)), b)

    def two(b, g, p):
        y = lam([C], lambda c: c(left, K(b)))
        c = lam([P, S], lambda f, r: g(lam([o], lambda x: f(x, b))))
        return op(y, c, lam([P, S], lambda f, h: b), b)

    def three(b, g, p):
        y = lam([C], lambda c: c(right, K(b)))
        c = lam([P, S], lambda f, r: g(lam([o], lambda x: f(b, x))))
        return op(y, c, lam([P, S], lambda f, h: b), b)

    def whole(b, g, p, mode='full'):
        y = lam([C], lambda c: c(left, K(c(right, K(b)))))
        c = lam([P, S], lambda f, h: f(h(b), p))
        if mode == 'full':
            return op(y, c, c, p)
        return double(y, (2, 1), c, c, p, MAIN, MAIN, mode)

    rows = [read(h, 0) for h in (one, two, three)] + [read(whole, 1)]
    for x in rows:
        check_row(x, True)
    assert normal(pack(rows)) == normal(J)

    for mode in ('full', 'no-new', 'no-old'):
        check_row(read(lambda b, g, p: whole(b, g, p, mode), 1), mode != 'no-new')

        def artificial(b, g, p):
            y = lam([C], lambda c: c(left, K(c(right, K(b)))))
            c = lam([P, S], lambda f, h: f(h(b), p))
            saved, fresh = (right, K(p)), (left, K(b))
            def backup(i, k):
                return c(*put(fresh, i, proj((2, 1)[i], k)))
            return formula(y, (2, 1), saved, fresh, p, backup, c, MAIN, mode)
        check_row(read(artificial, 1), mode != 'no-old')
    print('one product of four, two expected losses')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    controls()
    reuse()
    algebra()
    typed()
