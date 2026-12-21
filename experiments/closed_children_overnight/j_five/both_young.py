"""Section 23.3. The two younger second blocks, allowing earlier turns.

Only the exceptional comparisons additional to (D6). Positive checks
by typed normalization. The paper proves why an arbitrary successful
pruned prefix supplies the choices, and why blanks can be filled.
Python 3.9+, without -O.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from both_cross import compatible, label
from both_dd import (EXTRA, H, ORD, PLUS, ROWS, SPECIAL, SQUARE, V, VS, arrivals,
                     at_j, direct, mask, supply, turns)
from both_fixed import M, admit_z, build_u, cell_tree, finish, form, wx, wz, x, y
from both_id import cw, restore, vertical, vertical_tree
from both_merge import body, overlay, place, verify_rows, xx, yy

from bounded_returns import G, I, lam, normal, o, order, validate
from prefix_equation import cost
from prefix_three import witness


@lru_cache(None)
def closed(row):
    t = supply(row)
    validate(t, set())
    return t


HIT = normal(lam([o, G], lambda b, g: g(I)))


def reductions(t, rows):
    term = witness(2, 7, body(t, 7))
    validate(term, set())
    assert order(term.ty) == 5 and cost(term) == 7
    for row in rows:
        u = closed(row)
        test = lam([o, G], lambda b, g: term(u(b, g), b))
        assert normal(test) == HIT, (t, row)
    return len(rows)


BITS = tuple(product(range(2), repeat=2))
A = y(1, x(2))
B = x(2, y(1))


def turn(t, dx=0, dz=0):
    return place(t, range(7), (dx, dz))


@lru_cache(None)
def tests(m, dx=0, dz=0):
    return frozenset(turns(row, dx, dz) for i, row in enumerate(ROWS) if m >> i & 1)


class Left(NamedTuple):
    name: str
    s: tuple
    p: tuple
    h: tuple
    early: bool
    flags: tuple


def senders():
    for flags in BITS:
        yield Left('I', (), (), (), True, flags)
    for s in BITS:
        for flags in BITS:
            yield Left('J', s, (), (), True, flags)
        yield Left('J', s, (), (), False, (0, 0))
        for p, bit in product(BITS, (0, 1)):
            yield Left('K', s, p, (bit, 1), False, (0, 0))


@lru_cache(None)
def sender_rows(w, final_z, late):
    if w.name == 'K':
        plan = 'K', ('S', 0, 0)
        m = mask(lambda a, z: a != '!l' and admit_z((a, z), plan)
                 and compatible(a, z, w.name, w.s, w.p, w.h)
                 and not (z == '!l' and a in ('@lr', 'lr+lr')))
        return m & ~SPECIAL[0] if w.h[0] else m
    if w.name == 'I':
        m = ORD | H
    else:
        m = mask(lambda a, z: a != '!l' and at_j(a, z) and
                 compatible(a, z, 'J', w.s, (), ()))
    send = arrivals('J', ('S', int(final_z)))
    m &= send if w.name == 'I' else send | ~SQUARE
    m &= ~mask(lambda a, z: label(a) == 'c' and label(z) in M)
    m &= ~mask(lambda a, z: z == '!l' and not a.startswith('*')
               and (w.early or label(a) in M))
    if not w.early:
        m &= ~mask(lambda a, z: label(a) == 'c' and not a.startswith('*'))
    return m & ~SPECIAL[0] & (~SPECIAL[1] if late else -1)


@lru_cache(None)
def neighbor_rows(w):
    # True Z is right. The masks use local coordinates with both turns left.
    def keep(a, z):
        if not w.early or label(a) != 's':
            return True
        j = int(a[-1] == 'l')  # undo the local reflection of y
        if w.flags[j]:
            return z != '!l' or a.startswith('*')
        return z.lstrip('*') != 'l!r' or a.startswith('*')
    return (PLUS | ORD | V) & mask(keep)


@lru_cache(None)
def left_tree(w, f, final_z):
    # f=None leaves the incoming branch and the old restart exit blank.
    back = None if f is None else yy(
        3, turn(cell_tree(0, f, False, 1, 4, 5)[0], dx=1), x(2))
    exit0 = None if f is None else wz(4, y(0)) if final_z else y(0, wz(4))

    def branch(j):
        v = x(2) if w.s[j] else A
        r = yy(5, A, x(2))
        if w.name == 'K':
            if j:
                r = xx(0, x(2), y(0))
            else:
                r = x(2) if w.h[j] else yy(5, wz(0), x(2))
        return xx(4, y(4, v), r)

    if w.name == 'I':
        t = xx(0, x(2, wx(4)), exit0)
    else:
        l = yy(3, branch(0), branch(1))
        if w.name == 'J':
            r = x(2, y(3))
            t = xx(3, l, r if w.early else xx(0, r, exit0))
            if w.early:
                t = xx(0, t, exit0)
        else:
            r = yy(3, *(x(2) if bit else wz(5) for bit in w.p))
            t = xx(3, l, r)

    def other(bit):
        v = x(0, x(2)) if bit else x(2)
        return xx(3, xx(4, y(4, v), x(0, x(2))), wz(4))

    return yy(2, xx(6, t, back), yy(1, *(other(bit) for bit in w.flags)))


def incoming(name):
    return range(4 if name == 'I' else 2 if name == 'J' else 1)


@lru_cache(None)
def receiving_tree(opt, late, immediate):
    # Already in the actual right X direction, true Z left.
    n = form(opt)
    if immediate:
        assert n in 'JK' and late
        other = yy(0, A if n == 'J' else B, y(1))
        return yy(2, B, yy(5, yy(6, other, None), None))
    end = x(3, y(1))
    if n == 'I':
        t = y(1, wz(3))
    elif n == 'J':
        t = yy(3, end, y(1, x(3)))
    elif n == 'K':
        t = wz(3, y(1))
    else:
        t = yy(3, end, turn(cell_tree(0, opt[1], True, 3, 4, 5)[0], dx=1))
    u = yy(3, t[1], yy(0, t[2], y(1))) if late else yy(0, t, y(1))
    return yy(2, yy(6, u, None), None)


@lru_cache(None)
def receiver_rows(opt, f, late, immediate):
    n = form(opt)
    m = direct(opt) & arrivals(n, ('S', f))
    m &= ~mask(lambda a, z: a == '!l' and not z.startswith('*'))
    if late:
        m |= VS
        m &= ~mask(lambda a, z: label(z) == 'c' and not z.startswith('*'))
    return m | H if immediate else m


def meetings(w):
    for opt in ('I', 'J', 'K', *(('R', j, 1) for j in range(4))):
        n = form(opt)
        for final_z in (False, True):
            if final_z and (w.name == 'K' or n not in 'IJ'):
                continue
            if not final_z and n == 'I':
                continue
            for f in incoming(n):
                yield opt, f, final_z, False, False
                if n in 'JK' and w.name != 'K':
                    for immediate in (False, True):
                        yield opt, f, final_z, True, immediate


# The opposite Z direction. Local coordinates X=Z=left.
def neighbors():
    yield 'A', ('I', 0), PLUS | V | ORD, yy(2, A, yy(6, x(2), None))
    for opt, (_, v) in vertical(0, 1).items():
        n = form(opt)
        f = opt[2] if n in 'RS' else 0
        t = place(vertical_tree(0, 1, opt, v, None), [1, 2, 3, 4, 5, 6],
                  reverse=(False, True))
        yield 'T', (n, f), direct(opt), yy(2, t, None)
    for opt in ('J', 'K', *(('R', j, f) for j, f in product(range(4), (1, 2, 3)))):
        n = form(opt)
        f = opt[2] if n == 'R' else 0
        if n == 'R':
            l = cell_tree(0, opt[1], True, 2, 4, 5)[0]
            r = finish(f, lambda v=None: y(1, v), lambda v=None: x(2, v),
                       lambda v: wx(4, v))
            u = xx(3, l, r)
        else:
            u = A if n == 'J' else B
        yield 'B', (n, f), H | direct(opt), yy(2, B, yy(6, u, None))
    for name, _, rows, l, inc in cw(0):
        if name == 'S':
            continue
        m = mask(lambda a, z: (a, z) in rows)
        for f in range(4):
            plan = ('S', 0, 0), ('S', f, 0)
            base = turn(build_u(plan, 0, 15), 1, 1)[1]
            h = place(xx(2, l, base[1][1]), [1, 2, 3, 4, 5, 6])
            u = xx(3, place(inc, [2, None, 4, None, 5]),
                   place(base[2][1], [1, 2, 3, 4, 4]))
            yield 'C', ('S', f), m, yy(2, h, yy(6, u, None))


def check_positive():
    # For all seven-block trees use actual turns, even for a single part.
    total = Counter()
    choices = list(neighbors())
    assert Counter(k for k, *_ in choices) == {'A': 1, 'T': 47, 'B': 14, 'C': 44}
    left, right, covered = set(), set(), set()
    examples = {}
    for w in senders():
        p = left_tree(w, None, False)
        h = neighbor_rows(w)
        left.add((p, h))
        for opt, f, final_z, late, imm in meetings(w):
            l = left_tree(w, f, final_z)
            assert overlay(p, l) == l
            q = receiving_tree(opt, late, imm)
            right.add((q, imm))
            a = sender_rows(w, final_z, late)
            c = receiver_rows(opt, f, late, imm)
            assert a and c
            t = xx(1, l, q)
            rows = tests(a) | tests(c, 1)
            total['first pairs'] += 1
            total['first hits'] += reductions(t, rows)
            examples.setdefault((w.name, imm), (t, rows, h))
    for v, imm in right:
        for name, _, _, r in choices:
            if imm and name != 'T':
                continue
            body(xx(1, None, overlay(v, turn(r, 1, 1))), 7)
            total['right joins'] += 1
    for p, h in left:
        for name, rec, c, r in choices:
            a = h & arrivals('I', rec)
            rows = tests(a, 0, 1)
            total['second pairs'] += 1
            total['second hits'] += reductions(xx(1, p, turn(r, 1, 1)), rows)
            l = yy(2, None, p[2])
            covered.add((l, name, rec, c, r))
    for l, name, rec, c, r in covered:
        m = c & arrivals(rec[0], ('I', 0))
        assert m
        total['reverse pairs'] += 1
        total['reverse hits'] += reductions(xx(1, l, turn(r, 1, 1)), tests(m, 1, 1))
    for (sender, imm), (t, rows, h) in examples.items():
        name, rec, c, r = next(q for q in choices if q[0] == ('T' if imm else 'C'))
        v = xx(1, t[1], overlay(t[2], turn(r, 1, 1)))
        other = tests(h & arrivals('I', rec), 0, 1)
        other |= tests(c & arrivals(rec[0], ('I', 0)), 1, 1)
        total['whole hits'] += verify_rows(v, restore(EXTRA | rows | other), 7)
    print('partial left and right sides', len(left), len(right))
    print('checks', dict(total))
    assert (len(left), len(right)) == (56, 11)
    assert total == {'first pairs': 776, 'first hits': 361136, 'right joins': 1048,
                     'second pairs': 5936, 'second hits': 1632552, 'reverse pairs': 424,
                     'reverse hits': 108984, 'whole hits': 6134}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    check_positive()
