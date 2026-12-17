"""One second slot per arm. Typed tests for routes.md, Python 3.9+."""
from collections import Counter
from itertools import product

from bare import basic, const, proj
from diagonal import MAIN
from filtering import direct, put
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, left, read, right
from support import check_row

# The first item of ns is the arity of slot f.
# Arm i of f uses slot i+1. All arms of i+1 use f.
def star(ts):
    return (len(ts),) + tuple(ts), (tuple(range(1, len(ts)+1)),) + tuple(
        (0,)*n for n in ts)


def masks(ns, route, slots, b):
    """A sufficient syntactic check on one invocation, variables by identity."""
    assert len(slots) == len(ns)

    def uses(t, x):
        if t is x:
            return True
        return any(uses(child, x) for child in t.args)

    def form(z, n):
        xs = []
        while z.head == 'lam':
            v, z = z.args
            xs.append(v)
        assert len(xs) == n
        return z, tuple(i for i, x in enumerate(xs) if uses(z, x))

    terms = [form(z, n) for z, n in zip(slots, ns)]
    active = {k for k, (body, _) in enumerate(terms) if body is not b}
    for k, (_, used) in enumerate(terms):
        for i in used:
            if not active <= {k, route[k][i]}:
                return False
    return True


def formula(y, ns, route, saved, fresh, answer, backup, main, literal):
    """One call with the saved block and a new block. Print the unary parameters."""
    us, start = [], []
    for slot, n in enumerate(ns):
        start.append(len(us))
        f = fresh[slot]

        def rescue(i):
            v = route[slot][i]
            return saved[v](*([answer]*ns[v]))

        if slot == literal[0]:
            j = literal[1]
            us.append(lam([o], lambda z: f(*(z if l == j else backup(slot, l)
                                            for l in range(n)))))
            for i in range(n):
                if i != j:
                    us.append(K(rescue(i)))
        else:
            query = direct(y, ns, slot)
            us.append(lam([o], lambda z: f(*([z]*n))))
            for i in range(n):
                def cell(l, z):
                    if i == l:
                        return z
                    return query(*put((rescue(i),)*n, i, backup(slot, l)))
                us.append(lam([o], lambda z: f(*(cell(l, z) for l in range(n)))))

    def consume(*vs):
        def new(slot, n):
            a = start[slot]
            def call(*zs):
                if slot == literal[0]:
                    j = literal[1]
                    args = [x if i == j else vs[a+1+i-int(i > j)](x)
                            for i, x in enumerate(zs)]
                else:
                    args = [vs[a+1+i](x) for i, x in enumerate(zs)]
                return vs[a](saved[slot](*args))
            return lam([o]*n, call)
        return main(*(new(slot, n) for slot, n in enumerate(ns)))
    op = lam([S]*len(us), consume)
    assert order(op.ty) == 3
    return op(*us)


def place(y, ns, route, active, erased, answer, source=MAIN, literal=MAIN):
    types = [basic(n) for n in ns]

    def outer(*fs):
        def visit(*vs):
            def backup(i, k):
                term = active if source == (i, k) else erased
                return term(*put(vs, i, proj(ns[i], k)))
            return formula(y, ns, route, fs, vs, answer, backup,
                           active if source == MAIN else erased, literal)
        return y(lam(types, visit))
    return y(lam(types, outer))


def operation(ns, route, mode):
    slots = [basic(n) for n in ns]
    c = arrow(*slots, o)
    y = arrow(c, o)
    main = MAIN
    if mode == 'original':
        term = lam([y, c, c, o], lambda yy, f, d, b: yy(f))
    else:
        last = (0, ns[0]-1)
        src = last if mode == 'switch' else main
        lit = last if mode == 'literal' else main
        term = lam([y, c, c, o], lambda yy, f, d, a: place(
            yy, ns, route, f, d, a, src, lit))
    assert [order(t) for t in (c, y, term.ty)] == [3, 4, 5]
    return term


def sequence(ts, ks, after, cut=None):
    """Call each arm's own slot. The first or last carries the surviving g."""
    ns, route = star(ts)
    slots = [basic(n) for n in ns]
    count = len(ts)
    source = 0 if after else count-1
    ct = arrow(*slots, o)

    def row(b, g, p):
        def supply(c):
            def at(i, x=None):
                v = i+1
                if after and i == 0:
                    rr = lam([o]*ts[i], lambda *zs: at(i+1, zs[ks[i]]))
                elif i+1 < count:
                    rr = const(ts[i], at(i+1, x))
                elif after:
                    rr = const(ts[i], x)
                else:
                    rr = proj(ts[i], ks[i])
                args = (proj(count, i),)+tuple(
                    rr if k == v else const(n, b) for k, n in enumerate(ns) if k)
                assert masks(ns, route, args, b)
                return c(*args)
            return at(0)
        y = lam([ct], supply)

        def cb(head):
            def body(f, *rs):
                def arm(i):
                    if i == cut:
                        return b
                    def ask(z):
                        return rs[i](*put((b,)*ts[i], ks[i], z))
                    if i == source:
                        return head(lam([o], ask))
                    return ask(b)
                return f(*(arm(i) for i in range(count)))
            return lam(slots, body)
        active, dark = cb(g), cb(lam([S], lambda _: b))
        return y, active, dark, b
    return row


def variants():
    stats = Counter()
    for ts in ((1, 2), (2, 3, 2), (4, 2, 1, 3), (2,)*6):
        ns, route = star(ts)
        ops = {s: operation(ns, route, s) for s in ('original', 'main', 'switch', 'literal')}
        passes = []
        for after, end in product((True, False), (False, True)):
            ks = tuple(n-1 if end else 0 for n in ts)
            inputs = sequence(ts, ks, after)
            for name in (('original', 'main') if after else ('original', 'switch', 'literal')):
                r = read(lambda b, g, p: ops[name](*inputs(b, g, p)), 0)
                check_row(r, True)
                stats['successful'] += 1
                if name in ('main', 'switch'):
                    passes.append(r)
            for i in range(len(ts)):
                broken = sequence(ts, ks, after, i)
                check_row(read(lambda b, g, p: ops['original'](*broken(b, g, p)), 0), False)
                stats['cut losses'] += 1
            wrong = ops['switch' if after else 'main']
            check_row(read(lambda b, g, p: wrong(*inputs(b, g, p)), 0), False)
            stats['erased source'] += 1
        assert normal(pack(passes)) == normal(J)
        stats['products'] += 1
    assert stats == {'successful': 40, 'cut losses': 60, 'erased source': 16, 'products': 4}
    print('star', dict(stats))

def obstruction():
    ns = (2, 1, 1)
    ty = arrow(P, S, S, o)
    route = ((1, 2), (0,), (0,))

    def data(b, g, p):
        def y(c):
            def third(x):
                args = (left, I, K(x))
                assert not masks(ns, route, args, b)
                return c(*args)
            return c(left, K(c(right, K(b), lam([o], third))), K(b))

        def cb(head):
            return lam([P, S, S], lambda f, r, t: f(r(t(b)), head(t)))
        return lam([ty], y), cb(g), cb(lam([S], lambda _: b)), b
    for mode in ('original', 'main', 'switch', 'literal'):
        op = operation(ns, route, mode)
        x = read(lambda b, g, p: op(*data(b, g, p)), 0)
        expected = {
            'original': lambda b, g, p: g(I),
            'main': lambda b, g, p: b,
            'switch': lambda b, g, p: g(K(g(I))),
            'literal': lambda b, g, p: g(K(b))
        }
        check_row(x, mode == 'original')
        assert normal(x) == normal(read(expected[mode], 0))

    def look(b, g, p):
        y = data(b, g, p)[0]
        def body(f, r, t):
            return f(r(b), g(t))
        return y(lam([P, S, S], body))
    check_row(read(look, 0), False)
    assert normal(read(look, 0)) == normal(read(lambda b, g, p: g(K(b)), 0))
    for k in (1, 2):
        # The forced miss persists regardless of the saved fallback slot on arm 1.
        other = ((k, 2), (0,), (0,))
        op = operation(ns, other, 'switch')
        row = read(lambda b, g, p: op(*data(b, g, p)), 0)
        assert normal(row) == normal(read(lambda b, g, p: g(K(g(I))), 0))

    def repair(b, g, p):
        y, c, d, a = data(b, g, p)
        # At this supply the first unary must pass the last re-entry on its own.
        # Check the fixed instance by using a saved identity there.
        types = [P, S, S]
        def outer(f, r, t):
            def inner(fresh, v, w):
                def backup(i, k):
                    return (c if (i, k) == (0, 1) else d)(
                        *put((fresh, v, w), i, proj(ns[i], k)))
                return formula(y, ns, route, (f, I, t), (fresh, v, w), b, backup, d, MAIN)
            return y(lam(types, inner))
        return y(lam(types, outer))
    check_row(read(repair, 0), True)

    def need_old(b, g, p, drop):
        types = [P, S, S]
        y = lam([ty], lambda c: c(K(K(b)), K(c(left, I, K(b))), K(b)))
        c = lam(types, lambda f, r, t: r(g(lam([o], lambda x: f(x, b)))))
        d = lam(types, lambda f, r, t: r(b))
        if drop is None:
            return y(c)
        def outer(f, r, t):
            def inner(fresh, v, w):
                def backup(i, k):
                    return d(*put((fresh, v, w), i, proj(ns[i], k)))
                return formula(y, ns, route, (f, I if drop else r, t),
                               (fresh, v, w), b, backup, c, MAIN)
            return y(lam(types, inner))
        return y(lam(types, outer))
    for drop in (None, False, True):
        check_row(read(lambda b, g, p: need_old(b, g, p, drop), 0), not drop)
    print('three-slot control, original and local repair pass, repair fails on the other supply')


def vectors():
    """Lift every first arm to its own binary slot. Use misses off the tested pair."""
    from ray import node, value
    from twoslots import trees, profiles, evaluate, positive
    from diagonal import common, actual, needed

    def expand(pair, n):
        x, r = pair
        out = (x,)+(0,)*n
        if x >= 2:
            out = put(out, x-1, r)
        else:
            assert not r
        return out

    def lift(c):
        return node(0, *(arm if type(arm) is int else node(i, *arm[1])
                         for i, arm in enumerate(c[1], 1)))

    stats = Counter()
    for n in (2, 3):
        ns, route = star([2]*n)
        for word, end in profiles(n, 2):
            if not word or end == 1:
                continue
            pref = word[0]
            for tree in trees(0, n, 2):
                if not evaluate(tree, (word, end)):
                    continue
                c = lift(tree)
                assert all(value(c, expand(b, n)) for b in positive(tree))
                for lit in (MAIN, *((0, i) for i in range(2, n+2)),
                            *((i, k) for i, k in product(range(1, n+1), (2, 3)))):
                    j = lit[1] if lit[0] == 0 else pref
                    for old in common(word, end, j):
                        a = expand(old, n)
                        bs = needed(old, j, actual(tree, word, end), lit[0] != 0)
                        for now in bs:
                            b = expand(now, n)
                            def at(v):
                                h, f = a[v], b[v]
                                if f < 2:
                                    return f
                                r = a[route[v][h-2]] if h >= 2 else 0
                                if v == lit[0]:
                                    if f != lit[1]:
                                        return value(c, b)
                                    return h if h < 2 or f == h else int(r != 0)
                                if h < 2 or f == h:
                                    return h
                                if v:
                                    return 0  # assume no second probe
                                return value(c, b) if h == pref else int(r != 0)
                            x = tuple(map(at, range(n+1)))
                            promised = expand((1, 0), n) if x[0] == 1 else b
                            assert value(c, promised) and promised[0] in (1, j)
                            assert all(v == 0 or u == 1 or u == v for u, v in zip(x, promised))
                            stats[n] += 1
    assert stats == {2: 15352, 3: 891600}
    print('vectors', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    variants()
    obstruction()
    vectors()
