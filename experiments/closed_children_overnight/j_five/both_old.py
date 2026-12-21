"""Two different older second blocks in (D9). All trees have seven calls.

Each side has an A. The reduction for a side without A is in the text.
Run with Python 3.9+ without -O.
"""
from collections import Counter, defaultdict
from itertools import product

from both_certificate import add, cover
from both_dd import H, EXTRA
from both_distinct import (E, GX, XC, XL, XM, ZC, ZL, ZM, assembly, fill_old, gate,
                           immediate, index, joined, plain, plans, shift, use_r)
from both_fixed import wx, wz, x, y
from both_id import restore
from both_merge import body, change, verify_rows, xx, yy
from both_young import tests, turn


AA = immediate(None)
FLAGS = tuple(product(range(2), repeat=2))


def choices(early):
    return FLAGS if early else ((0, 0),)


def direct(p, i, j=0):
    """AA or AT. If sending to the other old side, test it in advance."""
    t = shift(p, [i, 2, None, 3, 4, 5, 6]).tree
    h = 1-i
    if p.name == 'OT':
        w = t[1]
        back = (w[1], y(2, x(h)), x(h, y(2)), wz(3, y(2)))[j]
        return yy(i, yy(5, yy(h, w[1], back), w[2]), t[2])
    assert p.name == 'OA'
    if j:
        assert j == 1
        return yy(i, y(2, xx(3, x(i), x(h))), t[2])
    return t


def no_c():
    parts = dict.fromkeys(p for _, a, b in plain() for p in (a, b))
    for _, a, b in plain():
        for i in (0, 1):
            p = a._replace(tree=direct(a, i))
            q = b._replace(tree=direct(b, i))
            body(xx(2, joined(p, q), None), 7)
    for p, q in product(parts, repeat=2):
        a, b = fill_old(p, q), fill_old(q, p)
        if a and b:
            yield assembly(2, direct(p, 0), direct(q, 1)), a, b, 0, 0


def base(p, i):
    v = shift(p, [i, 2, 3, 4, 5, 6])
    if p.name == 'OI':
        t = change(v.tree, x(i, y(2)), x(i, y(1-i, y(2))))
        return v._replace(tree=t, rows=p.rows & ~(XC & ZM & ~ZL))
    return v


def earlier_c():
    for start, (name, a, b) in product(plans(), plain()):
        p = base(start, 0)
        for q, r in [(a, b)] if name == 'AA' else [(a, b), (b, a)]:
            j = index(p)
            if q.name == 'OA' and j != 1:
                continue
            if q.f != int(q.receive == 'R'):
                continue
            first = fill_old(q, p)
            second = fill_old(AA, r), fill_old(r, AA)
            if not first or not all(second):
                continue
            left = direct(q, 1, j)[1]
            right = turn(direct(r, 1), dz=1)[2]
            if name == 'AA':
                right = y(2, xx(3, x(1), wz(4)))
            t = assembly(2, p.tree, yy(1, left, right))
            yield t, p.rows, first, *second


def later_k(p):
    for bits in product(range(3), range(3), range(2), range(2)):
        def arm(j):
            return (wz(5), x(1), xx(0, x(1), y(0)))[bits[j]]
        left = yy(3, *(xx(4, y(4, x(1)), arm(j)) for j in range(2)))
        u = xx(3, left, yy(3, arm(2), arm(3)))
        rows = p.rows
        for group, value in zip(GX[2:], bits):
            exclude = (H, ZC & ~ZL, (ZC & ~E) | (H & ~XL))[value]
            rows &= ~(group & exclude)
        yield p._replace(tree=change(p.tree, x(3, y(3, x(1))), u),
                         rows=rows, bits=bits)


def later(p):
    """Later C. Result includes whether (Y3) applies and whether x_0 is met."""
    if p.name == 'OK':
        for u in later_k(base(p, 1)):
            yield u, False, False
        return
    if p.name == 'OR':
        yield base(use_r(p), 1), False, False
        return
    v = base(p, 1)
    yield v._replace(rows=v.rows & ~(ZC & XM & ~ZL)), False, False
    j = index(v)
    if j == 2:
        return
    for early in (True,) if p.name == 'OI' else (True, False):
        rows = v.rows & ~(((ZC & ~E) | XC) & XM & ZM)
        if j == 3:
            rows &= ~(ZC & XM)
        rows &= ~(H & ~XL) if early else ~(((H & XM) | XC) & ~XL)
        back = y(0, wz(4)) if j == 1 else wz(4, y(0))
        u = v.tree[1]
        front = x(1, wx(4)) if p.name == 'OI' else u[1]
        if early:
            w = xx(0, front, back)
        else:
            w = xx(3, front[1], xx(0, front[2], back))
        yield v._replace(tree=yy(1, (u[0], w, u[2]), v.tree[2]), rows=rows), early, True


def neighbor(bits, back):
    def child(bit):
        v = x(0, x(1)) if bit else x(1)
        return xx(3, xx(4, y(4, v), yy(5, x(1), wz(6))), back)
    return yy(2, *(child(b) for b in bits))


def later_c():
    """Single C with an exceptional d transfer to A."""
    for start in plans():
        # Line three concerns the transfer to A. A can send back to any S index.
        if index(start) != 3:
            continue
        for q, early, meet in later(start):
            if not meet:
                continue
            for (name, a, b), bits in product(plain(), choices(early)):
                first = direct(a, 0, 1)[1]
                last = turn(direct(b, 0), dz=1)[2]
                if name == 'AA':
                    last = y(2, xx(3, x(0), wz(4)))
                l = yy(0, first, last)
                r = yy(1, q.tree[1], neighbor(bits, wz(4)))
                yield (assembly(2, l, r), fill_old(a, q), q.rows,
                       fill_old(b, AA), fill_old(AA, b) & gate(bits))


def exit_tree(u, k, j):
    """Replace the unused arrival branch of C by the exit for (L5)."""
    h = 1-k
    out = (None, y(2, x(h)), x(h, y(2)), wz(4, y(2)))[j]
    if u[0] == 10:  # double separator at 5,6
        return xx(5, u[1], xx(6, u[2][1], out))
    return u[0], u[1], out


def aligned():
    options = [p for p in plans() if p.f == 0]
    for start, end in product(options, repeat=2):
        p = base(start, 0)
        for q, early, _ in later(end):
            l = yy(0, exit_tree(p.tree[1], 0, index(q)), y(2, xx(3, x(0), wz(4))))
            for bits in choices(early):
                r = yy(1, exit_tree(q.tree[1], 1, index(p)), neighbor(bits, wz(4)))
                a = fill_old(AA, AA)
                yield assembly(2, l, r), p.rows, q.rows, a, a & gate(bits)


def earlier_exit(p):
    """A return in the other column can take the former [x_0] exit."""
    t = p.tree[1]
    if p.name == 'OR' and p.bits == (3,) and p.f == 3:
        return change(t, yy(6, x(4), x(0)), yy(6, x(4), y(2, x(0))))
    u = t[2][2] if p.name == 'OR' and p.bits == (3,) else t[2]
    return change(t, u, (u[0], u[1], y(2, x(0))))


def opposite():
    for start, end in product(plans(), repeat=2):
        if index(start) != 1:
            continue
        p = base(start, 0)
        l = yy(0, earlier_exit(p), y(2, xx(3, x(0), x(1))))
        for q, early, meet in later(end):
            if index(q) != 1 and not meet:
                continue
            for bits in choices(early):
                r = yy(1, q.tree[1], neighbor(bits, x(0)))
                t = assembly(2, l, turn(r, dz=1))
                yield t, p.rows, fill_old(AA, p) & gate(bits), fill_old(AA, q), q.rows


def collect():
    counts = Counter()
    todo = defaultdict(int)
    for make in (no_c, earlier_c, later_c, aligned, opposite):
        for t, a, b, c, e in make():
            body(t, 7)
            add(todo, t, a, b)
            counts[make.__name__] += 1
            if c or e:
                add(todo, turn(t, dz=1), c, e)
                if counts[make.__name__] == 1:
                    rows = tests(a) | tests(b, 1) | tests(c, 0, 1) | tests(e, 1, 1)
                    counts['whole'] += verify_rows(t, restore(EXTRA | rows), 7)
    print('choices', dict(counts), flush=True)
    return counts, todo


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    totals, required = collect()
    assert totals == {'no_c': 604, 'earlier_c': 1553, 'later_c': 1728, 'aligned': 704,
                      'opposite': 6720, 'whole': 4666}
    assert cover(required) == (22014, 126, 10692780, 2482, 37831)
