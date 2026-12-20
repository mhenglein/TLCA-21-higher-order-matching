"""All sets when one of the two first directions is fixed, Section 23.3.

Check the constructive part by direct typed reduction. The necessity
proof in the paper applies to arbitrary trees. No depth cutoff is used
to reject a list. Python 3.9+.
"""
from collections import Counter
from itertools import product

from both_chains import DIRS, GUARDS, cases, first, request
from both_directions import kind, accepts
from both_five import tree
from bounded_returns import b, order, validate
from lists_prepare import check
from prefix_equation import cost
from prefix_three import witness


def rows():
    for X, Z in cases():
        x, z = X.lstrip('*'), Z.lstrip('*')
        if first(x) != 'l' or (x not in GUARDS and z not in GUARDS):
            continue
        yield (X, Z), (kind(x), kind(z) if first(z) in DIRS else z, first(z))


ROWS = dict(rows())
M = 'cdept'


def split(x, z):
    """List the one-letter leading guards entailed by !lr."""
    return ((x, '!l'), (x, '!r')) if z == '!lr' else ((x, z),)


def form(o):
    return o if isinstance(o, str) else o[0]


def subtype(x):
    # In the order @ll (including lr+ll), @lr, lr+rl, lr+rr.
    assert kind(x) == 't'
    return int(x[-1] == 'r') + 2*int(x.lstrip('*').startswith('lr+r'))


def prefix_u():
    for old in (0, 1):
        for a, c in product('TAB', repeat=2):
            mixed = a+c in ('AB', 'BA') and not old
            for mask in range(16) if mixed else [15]:
                yield (a, c), old, mask
        for swap, o, j in product((False, True), 'TAB', range(4)):
            for f in (1, 2, 3) if o == 'T' else (0,):
                s = ('S', j, f)
                yield ((s, o) if swap else (o, s)), old, 15
        for j, f in product(range(4), repeat=2):
            yield (('S', j, 0), ('S', f, 0)), old, 15


def admit_u(row, plan, old, mask):
    x, z = row
    a, c, h = ROWS[row]
    if a not in M:
        return a in 'hs'
    if a == 'c' and old and not z.startswith('*'):
        return False
    if c in ('-', '!'):
        return c == '!' and a != 'c'
    if h == '!':
        o = plan[DIRS.index(c[1])]
        if o == 'T':
            return a != 'c'
        if o == 'A':
            return a == 'p' or (old and a == 't')
        if o == 'B':
            return a == 'p' or (a == 't' and (mask >> subtype(x)) & 1)
        return False
    i = DIRS.index(h)
    o, q = plan[i], plan[1-i]
    if o in ('A', 'B'):
        if a == 'd' or (o == 'B' and a == 'c'):
            return False
        if o == 'B' and q == 'A' and not old and a == 't' and c == 'c':
            return not (mask >> subtype(x)) & 1
        return True
    if o == 'T':
        if a == 'c' and old:
            return False
        j = {'T': 1, 'A': 2, 'B': 3}[q] if isinstance(q, str) else q[2]
        if j == 2 and old and a == 't' and c == 'c':
            return True
        return accepts(j, a, c)
    return accepts(o[1], a, c)


def prefix_z():
    def options(o, opposite):
        if o in 'IJK':
            return [o]
        if opposite == 'I':
            indices = (0, 1, 2, 3) if o == 'S' else (1, 2, 3)
        elif opposite == 'J':
            indices = (0, 1) if o == 'S' else (1, 2)
        else:
            indices = (0,)
        return [(o, j, f) for f in indices for j in range(4 if o == 'R' else 8)]
    for d, e in product('IJKSR', repeat=2):
        yield from product(options(d, e), options(e, d))


def admit_z(row, plan):
    a, c, h = ROWS[row]
    if c in ('-', '!'):
        return c == '!'
    i = DIRS.index(c[1] if h == '!' else h)
    o, q = plan[i], plan[1-i]
    m, n = form(o), form(q)
    if h == '!':
        return a in {'S': '', 'I': '0hcdespt', 'J': 'despt',
                     'K': 'spt', 'R': 's'}[m]
    if m == 'S':
        j = o[1]
        return accepts(j, a, c) if j < 4 else accepts(j-4, c, a)
    if m == 'R':
        return accepts(o[1], a, c)
    if m == 'K':
        return a not in '0d'
    if m == 'I':
        if c not in M:
            return c in 'hs'
        if n == 'S':
            return accepts(q[2], c, a)
    if m == 'J':
        if a not in M:
            return a in 'hs'
        if c == '0':
            return False
        if a == 'c':
            tag = row[1].lstrip('*')[0]
            return tag == '+' or (tag == '@' and
                                  (n == 'I' or (n == 'S' and q[2] == 0)))
        if c in 'hs':
            return True
        if n == 'S':
            if q[2] == 0:
                return c != 'd'
            return a != 'd' and not (a == 'e' and c == 'c')
    # A change at k goes to the opposite arm.
    if n == 'I':
        return c != 'd'
    if a == '0' or (c == 'c' and a in 'hc'):
        return False
    if a in 'hs':
        return True
    if n == 'J':
        return c != 'd' and not (a == 'c' and c in 'et')
    if n == 'K':
        return a != 'd' and not (a == 'e' and c == 'c')
    assert n == 'R'
    return accepts(q[2], c, a)


def x(i, child=None):
    return 2*i, child, child


def y(i, child=None):
    return 2*i+1, child, child


def branch(i, d, direct, reverse):
    return (2*i+1, reverse, direct) if d else (2*i+1, direct, reverse)


def wx(i, child=None):
    return x(i, y(i, child))


def wz(i, child=None):
    return y(i, x(i, child))


def finish(j, first_mate, second_mate, fresh):
    if j == 1:
        return second_mate(first_mate())
    if j == 2:
        return first_mate(second_mate())
    assert j == 3
    return fresh(second_mate())


def cell_tree(d, j, swap, u, v, w):
    # N_j after the first change, then P_j in either order.
    first_slot, second_slot, other = (y, x, wx) if swap else (x, y, wz)

    def a(t=None):
        return second_slot(u, t)

    def c(t=None):
        return first_slot(v, t)

    def test(i, x_first, l, r):
        return (2*i, l, r) if x_first else branch(i, d, l, r)

    if j == 0:
        n = a(other(v))
    else:
        end = finish(j, a, c, lambda t: first_slot(w, second_slot(w, t)))
        n = test(v, swap, c(a()), end)
    return n, test(u, not swap, a(other(v)), n)


def build_u(plan, old, mask):
    u, k, h, z, w = old, 1-old, 2, 3, 4

    def arm(d, o):
        if o == 'A':
            return y(u, x(k))
        if o == 'B':
            vs = [x(k) if (mask >> j) & 1 else y(u, x(k)) for j in range(4)]
            return 2*w, (2*w+1, vs[0], vs[1]), (2*w+1, vs[2], vs[3])
        if o == 'T':
            return x(k, y(u))
        _, j, f = o
        direct, _ = cell_tree(d, j, False, u, z, w)
        incoming = finish(f, lambda t=None: y(u, t), lambda t=None: x(k, t),
                          lambda t: wx(w, t)) if f else x(k)
        return branch(h, d, direct, incoming)

    return (2*u, y(u, wz(k if old else z)),
            (2*k+1, arm(0, plan[0]), arm(1, plan[1])))


def build_z(plan):
    k, h, u, v, w = range(5)

    def arm(d, o):
        if o == 'I':
            return x(k, wx(u))
        if o == 'J':
            return 2*h, y(h, x(k)), x(k, y(h))
        if o == 'K':
            return wx(h, x(k))
        name, j, f = o

        def end(i):
            return finish(f or 1, lambda t=None: x(k, t),
                          lambda t=None: y(i, t), lambda t: wz(w, t))

        if name == 'S':
            direct = cell_tree(d, j % 4, j >= 4, u, v, w)[1]
            incoming = (2*u, y(u, x(k)), end(u)) if f else x(k, wx(u))
            return branch(h, d, direct, incoming)
        assert name == 'R'
        direct = cell_tree(d, j, False, h, v, w)[0]
        return 2*h, y(h, x(k)), branch(u, d, direct, end(h))

    return 2*k+1, arm(0, plan[0]), arm(1, plan[1])


def candidates():
    yield 'P', (), wx(0, wz(1)), frozenset(r for r in ROWS if ROWS[r][0] not in '0d')
    for p in prefix_u():
        yield 'U', p, build_u(*p), frozenset(
            r for r in ROWS if all(admit_u(v, *p) for v in split(*r)))
    for p in prefix_z():
        yield 'Z', p, build_z(p), frozenset(
            r for r in ROWS if all(admit_z(v, p) for v in split(*r)))


def maximal():
    groups = sorted(candidates(), key=lambda v: -len(v[3]))
    keep = []
    for item in groups:
        if not any(item[3] <= r[3] for r in keep):
            keep.append(item)
    assert len(groups) == 474 and len(set(r[3] for r in groups)) == 465
    assert len(keep) == 208 and len(ROWS) == 700
    assert frozenset.union(*(s for _, _, _, s in keep)) == ROWS.keys()
    assert sum(len(t[3]) for t in keep) == 113744
    assert Counter(t[0] for t in keep) == {'P': 1, 'U': 75, 'Z': 132}
    return keep


def answer(t):
    codes = {}

    def visit(s, i):
        if s is not None:
            code, l, r = s
            assert 0 <= code < 10
            codes[i] = code
            visit(l, 2*i)
            visit(r, 2*i+1)
    visit(t, 1)
    term = witness(2, 5, tree(codes, 5))
    validate(term, set())
    assert order(term.ty) == 5 and cost(term) == 5
    return term


def verify():
    keep = maximal()
    tests = {r: request(*r) for r in ROWS}
    print('maximal sets', len(keep), dict(Counter(t[0] for t in keep)))
    for name, opt, t, allowed in keep:
        term = answer(t)
        for row, u in tests.items():
            try:
                check(term(u, b), 0, row in allowed)
            except AssertionError as exc:
                raise AssertionError((name, opt, row)) from exc
    print('typed tests', len(keep)*len(tests), 'hits', sum(len(g[3]) for g in keep))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    verify()
