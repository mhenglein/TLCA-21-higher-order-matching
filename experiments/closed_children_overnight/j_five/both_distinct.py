"""Shared choices for the two distinct second blocks in (D9).

Local coordinates have both true directions left. Combine parts by
reflecting y for the other column and x for the other side. The mask
positions are both_dd.ROWS. Python 3.9+ without -O.
"""
from functools import lru_cache

import both_dd as d
import both_id as old
from both_cross import detail, label
from both_directions import accepts
from both_fixed import M, admit_z, form, x, y
from both_merge import change, overlay, place, xx, yy
from both_young import turn


XC = d.mask(lambda a, z: label(a) == 'c')
ZC = d.mask(lambda a, z: label(z) == 'c')
XM = d.mask(lambda a, z: label(a) in M)
ZM = d.mask(lambda a, z: label(z) in M)
XL = d.mask(lambda a, z: a.startswith('*'))
ZL = d.mask(lambda a, z: z.startswith('*'))
E = d.SPECIAL[0] | d.SPECIAL[1]
SAME = d.H & d.mask(lambda a, z: label(a) == 's')
FULL = d.ORD | d.H | d.V
assert FULL == (1 << 347)-1


def number(word):
    """Group number in (L3), or -1 outside the six groups."""
    w = word.lstrip('*')
    b = int(w[-1] == 'r')
    if w.startswith(('+', 'l+l')):
        return b
    if w.startswith(('@', 'lr+l')):
        return 2+b
    if w.startswith(('l+r', 'lr+r')):
        return 4+b
    return -1


GX = tuple(d.mask(lambda a, z: number(a) == j) for j in range(6))
GZ = tuple(d.mask(lambda a, z: number(z) == j) for j in range(6))


@lru_cache(None)
def decide(bits):
    """A one excludes the unstarred X=c combination in (L3)."""
    reject = 0
    for j, group in enumerate(GZ):
        reject |= group & (XC if bits >> j & 1 else d.V)
    return FULL & ~(reject & ~ZL)


PADDING = 1 << d.ROWS.index(('l!', 'l!'))


def indexed(p, q):
    """Admissible f before testing any of the actual starting rows."""
    if q.receive not in 'RS':
        return q.f == 0
    lo = int(q.receive == 'R')
    hi = {'I': 3, 'J': lo+1}.get(p.send, lo)
    return lo <= q.f <= hi


def receive(p, q):
    rows = d.need(p, d.recipient(q))
    assert (rows & PADDING) if indexed(p, q) else not rows
    return rows


def shift(p, pos):
    return p._replace(tree=place(p.tree, pos))


def joined(p, q):
    return overlay(p.tree, turn(q.tree, dz=1))


# Start at i=1 with old second block 0. Index 2 is free when possible.
A0 = y(1, x(0))


def immediate(t):
    return d.Part('OA', 'I', 'I', 0, d.ORD | SAME | (d.V & ZL), t)


def plain():
    """AA and AT. A is first. Each output already includes the other arm."""
    a = immediate(y(0, A0))
    yield 'AA', a, a
    for opt, (_, v) in old.vertical(0, 1).items():
        t = old.vertical_tree(0, 1, opt, v, x(1))
        u = place(d.flip(t), [1, 0, 3, 4, 5, 6])
        u = change(u, x(0), A0)
        side = yy(0, u, A0)
        m = form(opt)
        f = opt[2] if m in 'RS' else 0
        rows = d.direct(opt) & ~(d.V & ~ZL)
        # Keep a partial A so it does not need the direct test on T.
        route = yy(6, A0, None) if old.long_arm(opt) else A0
        a = immediate(yy(0, A0, yy(5, route, None)))
        t = d.Part('OT', m, m, f, rows, side, (opt,))
        assert joined(a, t) == turn(side, dz=1)
        yield 'AT', a, t


@lru_cache(None)
def c_rows(name, j):
    """Old C opposite A. In I and J the square uses (L5)."""
    def direct(a, z):
        m, n = label(a), label(z)
        if a == '!l':
            return False
        if name in 'KR':
            opt = ('R', j, 0) if name == 'R' else 'K'
            return admit_z((a, z), (opt, ('S', 0, 0)))
        if z == '!l':
            return name == 'I' or m in 'despt'
        if name == 'I':
            if n not in M:
                return n in 'hs'
            if m not in M:
                return m == 's' or (m == 'h' and n != 'c')
        else:
            assert name == 'J'
            if m not in M:
                return m in 'hs'
            if m == 'c':
                return detail(z) == '+'
            if n not in M:
                return n in 'hs'
        return accepts(j, n, m)
    return d.mask(direct)


def plans():
    """Use the old horizontal trees from (I9), retesting their rows here."""
    r = 0
    for name, _, t, selectors in old.wa(1):
        if name == 'S':
            continue
        for f in range(4):
            if f == 3 and selectors == (4, 5):
                tree = old.double_three(1, t)
            else:
                arm = old.ua_tree(1, 'S', f, selectors)
                tree = overlay(t, old.route(selectors, arm))
            tree = yy(0, tree, A0)
            for j in range(1, 4) if name in 'IJ' else [r]:
                yield d.Part('O'+name, 'S', 'S', f, c_rows(name, j), tree, (j,))
        if name == 'R':
            r += 1
    assert r == 4


def use_r(p):
    """In R with direct index zero or two keep a fresh Z test for t."""
    t = p.tree
    if p.name == 'OR' and p.bits[0] in (0, 2):
        u = t[1][1]
        w = xx(2, y(2, xx(3, y(3, x(0)), y(4, x(4)))), u[2])
        t = change(t, u, w)
    return p._replace(tree=t)


def index(p):
    return p.bits[0] if p.name in ('OI', 'OJ') else 1


def gate(flags):
    """(Y3) on the adjacent A. Bits are in the coordinates of C."""
    rows = FULL
    for j, bit in enumerate(flags):
        rows &= ~(GX[1-j] & ~XL & (d.H if bit else ZC))
    return rows


def fill_old(p, q):
    """A regular transfer to another old side."""
    rows = receive(p, q)
    if p.name == 'OA':
        rows &= ~(XC & ~ZL)
    return rows


def assembly(i, l, r):
    return xx(i, l, turn(r, dx=1))
