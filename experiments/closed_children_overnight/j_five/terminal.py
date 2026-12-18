"""Symbolic tests of simultaneous changes to the head and callback in §10.

Python 3.9+, standard library. One fresh unary variable at every ground
position, reused on copies of the same position. Follow typed evaluation.
For erased open callbacks use head reduction with path-consistent choices.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod

import choice_words as examples
import first_child as branches
from branch_sites import trees
from catalogue import BEFORE, INSIDE, catalogue, print_supply
from replay import G, I, K, S, Term, arrow, lam, normal, o, order
from rows import P, callback, check_row, left, read, right


def paths(tree, path=()):
    yield path
    for i, x in enumerate(tree[1]):
        yield from paths(x, path+(i,))


def node(tree, path):
    for i in path:
        tree = tree[1][i]
    return tree[0]


def tag(tree, names, env, path=()):
    """Inverse to quotation at a ground body, wrapping every node."""
    h, args = tree
    x = env[h]
    for i, t in enumerate(args):
        domain = x.ty[0]
        vs = []
        while domain != o:
            a, domain = domain
            vs.append(a)
        x = x(lam(vs, lambda *vals: tag(t, names, env+vals, path+(i,))))
    assert x.ty == o
    return names[path](x)


@lru_cache(None)
def operation(types, dirs=None, fresh=True, opened=False, label=None, queries=False):
    """The two calls of §10. A separate parameter receives the erased side."""
    c_type = arrow(*types, o)
    y_type = arrow(c_type, o)
    widths = []
    for t in types:
        n = 0
        while t != o:
            a, t = t
            assert a == o
            n += 1
        widths.append(n)

    def apply(b, y, main, a, side, *qs):
        def outer(*big):
            def inner(*small):
                def slot(s, n):
                    def play(*zs):
                        def arm(i):
                            z = zs[i] if dirs is None or dirs[s] == i else b
                            if n == 1:
                                return small[s](z)

                            nxt = a(*small)
                            if queries == 'pair':
                                nxt = qs[sum(widths[:s])+i](*big, *small)

                            def marked(*u):
                                def update(r, k):
                                    def payload(*v):
                                        if s == r:
                                            alt = side if label == (s, i) else a
                                            return u[s](*(nxt if i == j else alt(*big)
                                                          for j in range(n)))
                                        return big[r](*(u[r](*(v[j] if j == l else a(*u)
                                                               for l in range(k)))
                                                        for j in range(k)))
                                    return lam([o]*k, payload)
                                return a(*(update(r, k) for r, k in enumerate(widths)))
                            reply = y(lam(types, marked))
                            if queries in ('outer', 'both'):
                                q = qs[sum(widths[:s])+i]
                                slots = big+small if queries == 'both' else big
                                reply = q(*slots, reply, a(*big))
                            return small[s](*(z if j == i else reply for j in range(n)))
                        x = big[s](*(arm(i) for i in range(n)))
                        return small[s](*([x]*n)) if fresh else x
                    return lam([o]*n, play)
                return main(*(slot(i, n) for i, n in enumerate(widths)))
            return y(lam(types, inner))
        result = lam(types, outer)
        return result if opened else y(result)

    assert queries in (False, 'outer', 'both', 'pair')
    slots = types*2 if queries in ('both', 'pair') else types
    result = o if queries == 'pair' else arrow(o, o, o)
    holes = [arrow(*slots, result)]*sum(widths) if queries else []
    term = lam([o, y_type, c_type, c_type, c_type]+holes, apply)
    assert order(term.ty) == 5 and order(y_type) == 4 and order(c_type) == 3
    return term


def trace_open(t, size):
    # After exposing the leading binders, follow tags and at most one g.
    # Some negative cases exceed the recursion limit of the ordinary quoter.
    # A second rigid g already refutes a hit, regardless of its argument.
    depth = 0
    env = {}
    args = []
    ty = t.ty
    seen = []
    while ty != o:
        a, ty = ty
        args.insert(0, (Term(a, depth), {}))
        depth += 1
    assert depth == size+3
    under = False
    for _ in range(200000):
        if t.head == 'app':
            t, x = t.args
            args.append((x, env))
        elif t.head == 'lam':
            v, t = t.args
            env = {**env, v: args.pop()}
        elif t.head == 'var':
            t, env = env[t]
        elif not args or t.head == 1 and under:
            result = (t.head, ())
            for h in reversed(seen):
                result = h, (result,)
            return result
        else:
            assert len(args) == 1
            seen.append(t.head)
            t, env = args.pop()
            if seen[-1] == 1:
                under = True
                args.append((Term(o, depth),{}))
    raise RuntimeError('trajectory budget exceeded')


def observe(y_tree, c_tree, types, inside):
    ys, cs = tuple(paths(y_tree)), tuple(paths(c_tree))
    tags = [('y', p) for p in ys] + [('c', p) for p in cs]

    def calc(op=None, independent=False, restore=False, side_only=False):
        def computation(b, g, p, *marks):
            y_marks, c_marks = dict(zip(ys, marks)), dict(zip(cs, marks[len(ys):]))
            typ = arrow(*types, o)
            y = lam([typ], lambda c: tag(y_tree, y_marks, (b, c)))

            def use(h, labels):
                return lam(types, lambda *u: tag(c_tree, labels, (b, h, p)+u))
            m = use(g, c_marks)
            a = use(g if inside else lam([S], lambda _: b),
                    {x: lam([o], lambda z: z) for x in cs} if independent else c_marks)
            return y(m) if op is None else op(b, y, a if side_only else m, m if restore else a, m)

        t = lam([o, G, o]+[S]*len(tags), computation)
        raw = trace_open(t, len(tags))

        def word(expr):
            w = []
            while 3 <= expr[0] < 3+len(tags):
                w.append(tags[expr[0]-3])
                expr, = expr[1]
            return tuple(w), expr
        w, end = word(raw)
        if inside:
            assert end in ((0, ()), (2, ()))
            return w, end[0] == 2
        if end[0] != 1:
            return w, None
        v, end = word(end[1][0])
        return w, v if end == (3+len(tags), ()) else None
    return calc


def first(w):
    return tuple(dict.fromkeys(w))


def path_of(c, w, widths):
    """Read gamma from visits, and both paths of a before hit from its leaves."""
    seen = [a for side, a in w if side == 'c']
    gamma = {}
    path = ()
    while True:
        x = next((a for a in seen if a and a[:-1] == path), None)
        if x is None:
            break
        k = node(c, path)-3
        assert 0 <= k < len(widths) and k not in gamma
        gamma[k] = x[-1]
        path = x
    return path, gamma


def choices(c, w, v, widths):
    path, gamma = path_of(c, w, widths)
    if isinstance(v, tuple):
        assert w[-1][0] == v[-1][0] == 'c'
        rho, end = w[-1][1], v[-1][1]
        assert node(c, rho) == 1 and end[:len(rho)+1] == rho+(0,)
        assert node(c, end) == 3+len(widths)
        if path != rho:
            return ()
        for i, d in enumerate(end):
            if i == len(rho):
                continue
            k = node(c, end[:i])-3
            assert 0 <= k < len(widths) and gamma.setdefault(k, d) == d
    return tuple(product(*((gamma[i],) if i in gamma else range(n)
                           for i, n in enumerate(widths))))


def preserves(a, b, inside):
    """Exact implication on all assignments of the open unary names."""
    w, v = a
    t, u = b
    w, t = first(w), first(t)
    if not inside:
        return u is not None and t[:len(w)] == w and set(t+u) <= set(w+v)
    return (not v or u) and (u and w[:len(t)] == t or not v and t[:len(w)] == w)


def dark_form(expr, arities):
    """Read the tree of a typed lambda b F. ... directly, reducing repeated F."""
    args = [(Term(t, i), {}) for i, t in enumerate(
        [o]+[arrow(*([o]*(n+1))) for n in arities])]
    budget = iter(range(200000))

    def visit(t, env, stack, fixed):
        while True:
            if next(budget, None) is None:
                raise RuntimeError('dark tree budget exceeded')
            if t.head == 'app':
                t, x = t.args
                stack.append((x, env))
            elif t.head == 'lam':
                x, t = t.args
                env = {**env, x: stack.pop()}
            elif t.head == 'var':
                t, env = env[t]
            elif t.head == 0:
                assert not stack
                return 0
            else:
                i = t.head - 1
                assert len(stack) == arities[i]
                if i in fixed:
                    t, env = stack[-1-fixed[i]]
                    stack = []
                else:
                    return (i,)+tuple(visit(x, e, [], {**fixed, i: j})
                                      for j, (x, e) in enumerate(reversed(stack)))
    return visit(expr, {}, args[::-1], {})


def shorten(tree, path, fresh):
    if not path:
        return 0 if not tree or fresh else (tree[0],)+(0,)*(len(tree)-1)
    return (tree[0],)+tuple(shorten(t, path[1:], fresh) if i == path[0] else t
                           for i, t in enumerate(tree[1:]))


def open_tree(tree):
    return (3+tree[0], tuple(map(open_tree, tree[1:]))) if tree else (0, ())


def dark_test(supply, widths, stats):
    types = tuple(arrow(*([o]*(n+1))) for n in widths)
    y = normal(lam([o], supply))[1]
    for t in trees(widths, inside=False):
        c = open_tree(t)
        w, end = observe(y, c, types, True)()
        assert not end
        path, _ = path_of(c, w, widths)
        stats['dark trees'] += 1
        stats['terminal slot'] += node(c, path) >= 3
        stats['descendant cut'] += shorten(t, path, False) != t
        for fresh in (True, False):
            op = operation(types, fresh=fresh, opened=True)

            def body(b):
                m = lam(types, lambda *u: tag(c, {p: I for p in paths(c)}, (b, None, None)+u))
                return op(b, supply(b), m, m, m)
            got = dark_form(lam([o], body), widths)
            assert got == shorten(t, path, fresh), (widths, c, y, path, fresh, got)
            stats['assignments covered'] += prod(n+2 for n in widths)


def active_test(y, c, widths, stats):
    types = tuple(arrow(*([o]*(n+1))) for n in widths)
    compute = observe(y, c, types, False)
    w, v = compute()
    assert v is not None
    path, _ = path_of(c, w, widths)
    rho = w[-1][1]
    label = None
    unsafe = False
    if path != rho:
        d = next(i for i in range(len(path)) if path[i] != rho[i])
        label = node(c, path[:d])-3, rho[d]
        assert node(c, path) >= 3
        unsafe = any(side == 'c' and x[:len(path)] == path and len(x) > len(path)
                     for side, x in v)
    expected = not unsafe
    op = operation(types, fresh=False, label=label)
    chosen = compute(op, side_only=label is not None)
    restored = compute(op, restore=True)
    assert (chosen[1] is not None) == (restored[1] is not None) == expected, (
        y, c, path, rho, expected, chosen, restored)
    stats['outer tested'] += 1
    stats['outer rejected'] += unsafe
    stats['side chosen'] += label is not None
    return expected


def catalogue_tests():
    stats = Counter()
    types = (P, S)
    widths = (2, 1)
    ops = {ds: operation(types, ds) for ds in (None, (0, 0), (1, 0))}
    samples = {}
    for inside, group in enumerate((BEFORE, INSIDE)):
        samples[inside] = {key: normal(lam([o, G, o], lambda b, g, p: callback(t, b, g, p)))[1]
                           for key, t in group.items()}
    for before, within, code in catalogue():
        def supply(b):
            return print_supply(code, b)
        y = normal(lam([o], supply))[1]
        stats['heads'] += 1
        dark_test(supply, widths, stats)
        for inside, table in enumerate((before, within)):
            for key, hits in table.items():
                c = samples[inside][key]
                compute = observe(y, c, types, inside)
                old = compute()
                w, v = old
                assert bool(v if inside else v is not None) == hits
                if not inside:
                    new = compute(ops[None], restore=True)
                    assert bool(hits) == (new[1] is not None)
                    stats['fresh restored'] += 1
                    if not hits:
                        continue
                    assert first(w) == first(new[0]) and first(w+v) == first(new[0]+new[1])
                    assert active_test(y, c, widths, stats)
                dirs = choices(c, w, v, widths)
                stats['inside' if inside else 'before'] += 1
                if not dirs:
                    assert not inside
                    for op in ops.values():
                        assert compute(op)[1] is None
                        stats['rejected'] += 1
                    continue
                full = compute(ops[None])
                for d in dirs:
                    weak = compute(ops[d])
                    assert preserves(old, weak, inside)
                    assert preserves(weak, full, inside)
                    assert preserves(full, old, inside)
                    if inside:
                        stem = path_of(c, w, widths)[0]
                        expected = tuple(stem[:n] for n in range(len(stem)+1))
                        main = compute(ops[d], independent=True)
                        assert first(tuple(p for role, p in main[0] if role == 'c')) == expected
                        stats['main paths'] += 1
                    else:
                        assert first(w+v) == first(weak[0]+weak[1]) == first(full[0]+full[1])
                    stats['weak'] += 1
                    stats['revisited'] += len(first(w)) < len(w)
                    if len(dirs) == 1:
                        other = compute(ops[(1-d[0], 0)])
                        assert not preserves(old, other, inside)
                        if not inside:
                            assert other[1] is None
                        stats['opposite fails'] += 1
    assert stats['heads'] == 285 and stats['side chosen'] == 544
    print('binary, unary', dict(stats))


def three():
    stats = Counter()
    for mode in (*range(5), 'via', 'exit'):
        dark_test(lambda b: examples.supply(mode, b), branches.N, stats)
        if mode in (branches.NESTED, branches.TWICE):
            continue
        y = normal(lam([o], lambda b: examples.supply(mode, b)))[1]
        c = normal(lam([o, G, o], lambda b, g, p: examples.supplied(mode, b, g, (I,)*3)))[1]
        assert active_test(y, c, branches.N, stats) == (mode != 'exit')

    types = (P, S, S)
    callback_type = arrow(*types, o)

    def supplier(b):
        def y(c):
            return c(left, K(c(right, lam([o], lambda v: c(left, I, K(v))), K(b))), K(b))
        return lam([callback_type], y)

    def example(b, g):
        return lam(types, lambda f, r, t: f(r(t(b)), g(r)))
    widths = (2, 1, 1)
    dark_test(supplier, widths, stats)
    y = normal(lam([o], supplier))[1]
    c = normal(lam([o, G, o], lambda b, g, p: example(b, g)))[1]
    assert not active_test(y, c, widths, stats)
    expected = normal(lam([o, G], lambda b, g: g(I)))
    assert normal(lam([o, G], lambda b, g: supplier(b)(example(b, g)))) == expected
    for fresh in (True, False):
        def doubled(b, g):
            m = example(b, g)
            return operation(types, fresh=fresh)(b, supplier(b), m, m, m)
        def answer(b, g):
            return g(K(g(K(g(I))))) if fresh else g(lam([o], lambda x: g(K(x))))
        assert normal(lam([o, G], doubled)) == normal(lam([o, G], answer))
    print('three-slot controls', dict(stats))


def depth_tests():
    """An independent comparison using closed slot arguments and both normalizers."""
    stats = Counter()
    for k in range(1, 6):
        types = (P, P)+(S,)*k
        typ = arrow(*types, o)
        for j, reverse in product(range(k), (False, True)):
            a, z = (right, left) if reverse else (left, right)

            def supply(b):
                def y(c):
                    def reentry(v):
                        return c(a, a, *([I]*j+[K(v)]+[K(b)]*(k-j-1)))
                    inner = c(a, z, lam([o], reentry), *([K(b)]*(k-1)))
                    return c(a, a, K(inner), *([K(b)]*(k-1)))
                return lam([typ], y)

            def m(b, g):
                def tree(d, f, *u):
                    t = b
                    for r in u[::-1]:
                        t = r(t)
                    def fork(x, z):
                        return (z, x) if reverse else (x, z)
                    return d(*fork(f(*fork(t, g(u[0]))), f(g(I), b)))
                return lam(types, tree)

            y = normal(lam([o], supply))[1]
            c = normal(lam([o, G, o], lambda b, g, p: m(b, g)))[1]
            assert active_test(y, c, (2, 2)+(1,)*k, stats) == (j == 0)
            for restored in (False, True):
                def before(b, g, p):
                    dark = m(b, lam([S], lambda _: b))
                    op = operation(types, fresh=False, label=(1, int(not reverse)))
                    main = m(b, g) if restored else dark
                    return op(b, supply(b), main, main, m(b, g))
                check_row(read(before, 0), j == 0)
                stats['typed before'] += 1
            for fresh, r in product((True, False), range(k)):
                def inside(b, g, p):
                    erased = m(b, lam([S], lambda _: b))
                    h = operation(types, fresh=fresh, opened=True)
                    fs = (a, a)+tuple([I]*r+[K(p)]+[K(b)]*(k-r-1))
                    return h(b, supply(b), erased, erased, erased)(*fs)
                check_row(read(inside, 1), r == 0 and not fresh)
                stats['typed stops'] += 1
    print('re-entry', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    three()
    depth_tests()
    catalogue_tests()
