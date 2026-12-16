"""Bounded typed tests of focus.md. Python 3.9+, standard library only."""
from functools import lru_cache
from itertools import product

from replay import G, I, J, K, ROW, S, arrow, lam, normal, o, order, pack
from rows import P, callback, check_row, configs, left, read, right, tables


def slots(spec):
    return [arrow(*([o]*(r+1))) for r in spec]


def types(shape):
    children = [arrow(*slots(spec), o) for spec in shape]
    return [arrow(*children, o), *children]


def replace(t, i, value):
    return t[:i] + (value,) + t[i+1:]


def expand(t, path, node):
    if not path:
        assert t is None
        return node
    i, k = path[0]
    assert t[0] == i
    return replace(t, k+1, expand(t[k+1], path[1:], node))


def compile_scan(shape):
    # Inline gates while building the term. Each hole test refers only
    # to the actual c arguments, projections and larger forests.
    def build(y, *cs):
        @lru_cache(None)
        def scan(forest):
            def child(j):
                def body(*fs):
                    def tree(t, path):
                        if t is not None:
                            i = t[0]
                            return fs[i](*(tree(ch, path+((i, k),))
                                           for k, ch in enumerate(t[1:])))
                        fixed = dict(path)
                        assert len(fixed) == len(path)

                        def supply(i, r):
                            if i in fixed:
                                return lam([o]*r, lambda *xs: xs[fixed[i]])
                            extended = expand(forest[j], path, (i,)+(None,)*r)
                            bigger = replace(forest, j, extended)
                            return lam([o]*r, lambda *_: scan(bigger))
                        return cs[j](*(supply(i, r) for i, r in enumerate(shape[j])))
                    return tree(forest[j], ())
                return lam(slots(shape[j]), body)
            return y(*(child(j) for j in range(len(cs))))
        return scan((None,)*len(cs))
    return lam(types(shape), build)


@lru_cache(None)
def operators(shape):
    a = compile_scan(shape)

    def focus(j, spec):
        active = [i for i, r in enumerate(spec) if r]
        if not active:
            return a
        (i,) = active

        def build(y, *cs):
            def test(f):
                return a(y, *replace(cs, j, lam(slots(spec), f)))
            p = lam([o]*spec[i], lambda *xs: test(lambda *fs: fs[i](*xs)))
            z = a(y, *cs)
            result = cs[j](*replace((z,)*len(spec), i, p))
            return test(lambda *fs: result)
        return lam(types(shape), build)
    result = [a] + [focus(j, spec) for j, spec in enumerate(shape)]
    assert all(op.ty == arrow(*types(shape), o) and order(op.ty) == 5
               for op in result)
    return result


def check(row):
    hit = normal(row) == normal(ROW)
    check_row(row, hit)
    return hit


def compare(body, level, fns):
    def row(fn):
        def test(b, g, p):
            y, *cs = body(b, g, p)
            return y(*cs) if fn is None else fn(y, *cs)
        return read(test, level)
    hit = check(row(None))
    values = [check(row(fn)) for fn in fns]
    assert not hit or all(values)
    return int(hit), sum(values)


PAIR = ((2, 0), (1,))
C = arrow(P, o, o)
D = arrow(S, o)


def examples():
    a, first, second = operators(PAIR)

    def one(b, g, p):
        y = lam([C, D], lambda c, d: c(lam([o, o], lambda s, t: d(K(t))), d(I)))
        return y, lam([P, o], lambda f, w: g(lam([o], lambda x: f(b, x)))), \
            lam([S], lambda v: v(b))

    def two(b, g, p):
        return lam([C, D], lambda c, d: c(left, d(I))), \
            lam([P, o], lambda f, w: f(w, b)), lam([S], lambda v: g(v))

    good = []
    for example, right_choice in ((one, first), (two, second)):
        assert compare(example, 0, [right_choice]) == (1, 1)
        good.append(read(lambda b, g, p: right_choice(*example(b, g, p)), 0))
    assert normal(pack(good)) == normal(J)
    assert not check(read(lambda b, g, p: first(*two(b, g, p)), 0))
    assert not check(read(lambda b, g, p: a(*one(b, g, p)), 0))
    assert normal(pack(good[:1]+[
        read(lambda b, g, p: first(*two(b, g, p)), 0)])) != normal(J)

    # A divergent choice in one fixed term. Assign a binary selector
    # different projections in the two trials. The same issue arises if
    # one actual y selects which of the two children to inspect.
    def split(b, g, p, side):
        y, c, d = (one, two)[side](b, g, p)
        select = (left, right)[side]
        return select(first(y, c, d), second(y, c, d))
    assert normal(pack([read(lambda b, g, p: split(b, g, p, side), 0)
                        for side in range(2)])) == normal(J)
    print("Worked examples, packed controls and wrong choice passed")


def multiline():
    # Cover two active slots in one argument at the inside level.
    spec = ((2, 1),)
    a = compile_scan(spec)
    assert order(a.ty) == 5
    counts = [0, 0, 0]
    for _, expr, _ in configs():
        for u in tables()[0].values():
            def inputs(b, g, p):
                c = callback(u, b, g, p)
                return lam([c.ty], lambda f: expr(f, b, g)), c
            h, k = compare(inputs, 1, [a])
            counts = [counts[0]+1, counts[1]+h, counts[2]+k]
    print("Two-slot scan (trials, original hits, scan hits)", counts)
    assert counts[0] == 96 and counts[1] > 0


def bodies(level, live):
    # Generate reduced shapes of C or D. Codes b, success, w.
    leaves = [0, 1] if live else [0]
    cs = [(None, k) for k in leaves+[2]]
    cs += [('f', ij) for ij in product(leaves+[2], repeat=2)]
    ds = [(None, k) for k in leaves] + [('v', k) for k in leaves]
    if live and not level:
        # Include the full subset. Unlike an unconditional success
        # it fails at a constant function returning a ground success.
        cs += [('g', a) for a in range(1, 4)]
        ds += [('g', 1)]
    return cs, ds


def args(b, g, p, level, ccode, dcode):
    def first(f, w):
        kind, arg = ccode
        vs = [b, p if level else g(I), w]
        if kind is None:
            return vs[arg]
        if kind == 'g':
            return g(lam([o], lambda x: f(x if arg & 1 else b, x if arg & 2 else b)))
        return f(*(vs[k] for k in arg))

    def second(v):
        kind, arg = dcode
        if kind == 'g':
            return g(v)
        z = [b, p if level else g(I)][arg]
        return v(z) if kind == 'v' else z
    return lam([P, o], first), lam([S], second)


def many():
    a, first, second = operators(PAIR)
    for level, j in ((0, 0), (0, 1), (1, None)):
        cs = bodies(level, j != 1)[0]
        ds = bodies(level, j != 0)[1]
        fns = [a, first, second] if level else [first, second][j:j+1]
        trials = original = transformed = 0
        for ccode, dcode, mode in product(cs, ds, range(9 if level else 6)):
            def inputs(b, g, p):
                bs = args(b, g, p, level, ccode, dcode)

                def use(c, d):
                    return (
                        lambda: c(left, d(I)),
                        lambda: c(right, c(left, d(I))),
                        lambda: c(lam([o, o], lambda x, y: d(K(y))), d(I)),
                        lambda: d(lam([o], lambda x: c(left, x))),
                        lambda: c(lam([o, o], lambda x, y: c(right, x)), d(I)),
                        lambda: d(lam([o], lambda x: c(
                            lam([o, o], lambda y, z: d(K(z))), d(K(x))))),
                        lambda: c(K(K(p)), b),
                        lambda: d(lam([o], lambda x: c(right, c(left, p)))),
                        lambda: p,
                    )[mode]()
                return (lam([C, D], use), *bs)

            h, k = compare(inputs, level, fns)
            trials += 1
            original += h
            transformed += k
        print("Level", level, "focus", j, "(trials, hits, sum of hits over edits)",
              (trials, original, transformed))
        assert 0 < original < trials


def extremes():
    # Functional slot in the middle, several ground inputs and
    # another argument having no functional slots. Third child ground.
    shape = ((0, 3, 0), (0, 0), ())
    a, first, second, third = operators(shape)
    _, t, u, _ = types(shape)

    def before(b, g, p):
        y = lam([t, u, o], lambda c, d, x: c(b, lam([o]*3, lambda q, r, s: d(q, s)), x))
        c = lam(slots(shape[0]), lambda w, f, z: g(lam([o], lambda x: f(w, z, x))))
        return y, c, right, b
    assert compare(before, 0, [first]) == (1, 1)

    def after(b, g, p, source):
        y = lam([t, u, o], lambda c, d, x: c(b, lam([o]*3, lambda q, r, s: d(q, s)), x))
        c = lam(slots(shape[0]), lambda w, f, z: f(b, w, z))
        d = K(K(g(I))) if source == 1 else right
        return y, c, d, g(I) if source == 2 else b

    for idx, fn in ((1, second), (2, third)):
        assert compare(lambda b, g, p: after(b, g, p, idx), 0, [fn]) == (1, 1)
    print("Arity three, ground slots either side, first-order and ground children passed")


if __name__ == "__main__":
    examples()
    many()
    multiline()
    extremes()
