"""Finite outer bound for the minimal pairs in positive.md, Python 3.9+.

The one-call enumeration bounds the box. It cannot replace the two-sided
search inside it. Errors including all size and time limits mean unknown.
"""
from itertools import product
from math import prod
from _powers import a, c, domains, power
from _positive import frontier
from replay import lam, normal, o, order


def argument_trees(rs, degree, cap):
    # -1 as a shape choice stops at the constant value of that slot.
    # -1 as a syntax head denotes the literal a, -2 denotes c.
    if prod(r+1 for r in rs) > cap:
        raise RuntimeError('shape budget exceeded')
    all_shapes = tuple(product(*(range(-1, r) for r in rs)))
    left = cap

    def budget():
        nonlocal left
        left -= 1
        if left < 0:
            raise RuntimeError('representative budget exceeded')

    def build(group):
        if not group:
            yield -1, ()
            return
        repeat = [(-2, 0)]
        stop = [(-1, ())]
        for i, r in enumerate(rs):
            choices = {t[i] for t in group}
            if len(choices) == 1 and -1 not in choices:
                repeat.append((i, next(iter(choices))))
            else:
                kids = [tuple(t for t in group if t[i] == j) for j in range(r)]
                assert all(len(part) < len(group) for part in kids)
                for bunch in product(*(build(part) for part in kids)):
                    budget()
                    stop.append((i, bunch))
        for node in stop:
            for counts in product(range(degree+2), repeat=len(repeat)):
                budget()
                cur = node
                for (h, j), n in zip(repeat, counts):
                    for _ in range(n):
                        args = [(-1, ())]*(1 if h == -2 else rs[h])
                        args[j] = cur
                        cur = h, tuple(args)
                yield cur
    yield from build(all_shapes)


def realize(tree, xs):
    h, kids = tree
    if h == -1:
        return a
    f = c if h == -2 else xs[h]
    return f(*(realize(child, xs) for child in kids))


def data(y):
    k = len(domains(y.ty))
    used = set()

    def go(node):
        head, kids = node
        call = isinstance(head, int) and head < k
        if call:
            used.add(head)
        return int(call) + max((go(t) for t in kids), default=0)

    return go(normal(y)[1]), used


def read(term):
    assert term.ty == o
    head, args = normal(term)[1]
    n = 0
    while head == 'c':
        n += 1
        head, args = args[0]
    assert head == 'a' and not args
    return n


def corners(fs, gs, stats=None, cap=20000):
    """Return direct witnesses minimizing first and second respectively, or ()."""
    if not __debug__:
        raise RuntimeError('run without -O')
    fs, gs = tuple(fs), tuple(gs)
    types = tuple(f.ty for f in fs)
    assert types == tuple(g.ty for g in gs)
    count = 0
    hits = {}
    for idx, (f, g) in enumerate(zip(fs, gs)):
        assert order(f.ty) <= 4
        m, left = data(f)
        n, right = data(g)
        args = []
        for i, ty in enumerate(domains(f.ty)):
            forms = domains(ty)
            if i not in left | right:
                args.append([lam(forms, lambda *xs: a)])
                continue
            rs = tuple(len(domains(t)) for t in forms)
            args.append([lam(forms, lambda *xs: realize(tree, xs))
                         for tree in argument_trees(rs, max(m, n), cap)])
        for call in product(*args):
            count += 1
            if count > cap:
                raise RuntimeError('one-call budget exceeded')
            i, j = read(f(*call)), read(g(*call))
            if i == j:
                continue
            d = int(min(i, j) == 0)
            pair = i+d, j+d
            if pair not in hits:
                term = lam(types, lambda *us: power(d, us[idx](*call)))
                assert (read(term(*fs)), read(term(*gs))) == pair
                hits[pair] = term
    if stats is not None:
        stats.update(calls=count, direct=sorted(hits))
    if not hits:
        return ()
    return tuple((pair, hits[pair]) for pair in (min(hits), min(hits, key=lambda v: v[::-1])))


def unbounded(fs, gs, stats=None, cap=20000, search_cap=12000):
    """All positive unequal minimal pairs. No preset bound on either output."""
    fs, gs = tuple(fs), tuple(gs)
    sides = corners(fs, gs, stats, cap)
    if not sides:
        return {}
    ((i, q), zi), ((p, j), zj) = sides
    if stats is not None:
        stats['box'] = p, q
    if (i, q) == (p, j):
        return {(i, q): zi}
    return frontier(fs, gs, p, q, cap=search_cap)
