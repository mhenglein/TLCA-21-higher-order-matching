"""One immediate mate and one fresh second slot. Section 23.3, case ID.

Finite positive construction only. Plan selection for arbitrary trees,
the conjunction rule and the filling argument are in the paper.
Python 3.9+, without -O.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from both_chains import DIRS, GUARDS, cases
from both_cross import compatible, detail, label
from both_directions import accepts
from both_fixed import (M, ROWS, admit_u, admit_z, build_u, build_z,
                        cell_tree, finish, form, prefix_u, prefix_z, subtype,
                        wx, wz, x, y)
from both_fresh import heading, immediate_rows, orient, oriented
from both_merge import (body, change, left, overlay, place, reflected, short_z,
                        verify_rows, xx, yy)


# Orient D left, I right. The active rows reach y_k on D.
def active(a, z):
    if heading(z) not in ('l', 'r', '!l', '!r'):
        return False
    if a.lstrip('*') not in GUARDS and z.lstrip('*') not in GUARDS:
        return False
    if heading(a) == 'l':
        return True
    if a == '!l':
        return not z.startswith('!')
    return heading(a) == 'r' and label(a) in M and not (
        label(a) == 'c' and z.startswith('!'))


DOMAIN = frozenset(r for r in cases() if active(*r))
EXTRA = frozenset(map(reflected, immediate_rows(False)))


def group(test):
    return frozenset((a, z) for a, z in DOMAIN if test(a, z))


def right_x(a):
    return heading(a) == 'r'


def left_z(z):
    return heading(z) in ('l', '!l')


def ok_old(i, a, z):
    # Earlier y must be literal when first demanded under the pin at i.
    return not i or z.startswith('*') or not (
        a == '!l' or (right_x(a) and label(a) == 'c'))


def a_arm(i):
    return y(i, x(1-i))


def b_arm(i):
    return x(1-i, y(i))


def top(i, l, r, mode='a'):
    # W_Z(2), W_Z(0) or the split used with the old U choice.
    u = wz(2)
    if i and mode == 'a':
        u = wz(0)
    if i and mode == 'mix':
        u = xx(3, wz(2), wz(0))
    return xx(i, yy(1-i, l, r), y(i, u))


def at_a(i, a, z):
    if not ok_old(i, a, z):
        return False
    if a == '!l':
        return True
    if z.startswith('!'):
        return pin_at_a(i, a)
    return label(a) not in '0d'


def pin_at_a(i, a):
    if i:
        return label(a) in 'spt'
    return label(a) == 'p' if right_x(a) else detail(a) in '+@'


def before_a(i, a, z):
    if a == '!l':
        return not i and label(z) in 'sdept'
    if z.startswith('!'):
        return True
    m, n = label(a), label(z)
    if right_x(a) and m == 'c' and (i or n in 'hc'):
        return False
    if n not in M:
        return n in 'hs'
    if n == 'c':
        return pin_at_a(i, a)
    return m not in '0d'


def before_b(a, z):
    if a == '!l':
        return label(z) in 'spt'
    if z.startswith('!'):
        return True
    n = label(z)
    return n not in '0d' and not (right_x(a) and label(a) == 'c' and n in 'hce')


def simple():
    for i in (0, 1):
        aa = group(lambda a, z: at_a(i, a, z))
        ba = group(lambda a, z: (before_a if left_z(z) else at_a)(i, a, z))
        yield 'AA', [(top(i, a_arm(i), a_arm(i)), aa)]
        yield 'BA', [(top(i, b_arm(i), a_arm(i)), ba)]
    yield 'BB', [(top(0, b_arm(0), b_arm(0)), group(before_b))]


@lru_cache(None)
def vertical(i, d):
    """Ordinary Z in direction d. X on the right has an immediate mate."""
    result = {}
    for p in prefix_z():
        if p[1-d] != 'I':
            continue
        allowed = oriented({r for r in ROWS if r[1] != '!lr' and admit_z(r, p)}, d)
        rows = group(lambda a, z: (a, z) in allowed and ok_old(i, a, z))
        result[p[d]] = rows, orient(build_z(p), d)[1]
    assert len(result) == 47
    return result


def long_arm(o):
    return form(o) in 'SR' and o[1] == 3


def vertical_tree(i, d, o, v, incoming):
    # Insert the other group's incoming part in the unused Z direction.
    if not d:
        if not long_arm(o):
            if form(o) == 'S' and o[1] == 7:
                p = place(short_z(('I', o)), reverse=(False, True))
                v = orient(p, 0)[1]
            return yy(2, place(v, [i, 3, 4, 5, 5]), incoming)
    elif not long_arm(o):
        if form(o) == 'S' and o[1] == 7:
            v = orient(short_z(('I', o)), 1)[1]
        return yy(4, incoming, place(v, [i, 2, 3, 5, 5]))
    for h in (1, 2):
        v = change(v, wx(4, x(h)), wx(3, x(h)))
    end = x(4, y(3))
    pos = [i, 5, 2, 3, 4] if form(o) == 'S' else [i, 2, 5, 3, 4]
    v = change(place(v, pos), y(4, end), end)
    return yy(4, yy(5, incoming, end), v) if d else yy(4, v, yy(5, end, incoming))


def ta():
    for i in (0, 1):
        fixed = group(lambda a, z: not left_z(z) and at_a(i, a, z))
        for o, (rows, v) in vertical(i, 0).items():
            t = vertical_tree(i, 0, o, v, x(1-i))
            yield 'TA', [(top(i, t, a_arm(i)), rows | fixed)]


def after_j(i, a, z):
    m, n = label(a), label(z)
    if z == '!l':
        return m in 'despt'
    if m not in M:
        return m in 'hs'
    if m == 'c':
        return detail(z) == '+'
    if n not in M:
        return n in 'hs'
    if n == 'c':
        return m in 'pt' if i else detail(a) == '@'
    return m != 'd'


def split_s(j, k):
    # Direct cell with a spare right exit (or two right turns).
    if j == 3:
        n = cell_tree(0, 3, False, 2, 4, 5)[0]
        return xx(2, yy(3, y(2, wz(4)), x(k)), xx(3, n, None)), (2, 3)
    if j == 7:
        a = yy(2, x(2, wx(5)), yy(4, y(3, x(2)), x(k)))
        return xx(3, a, xx(4, yy(2, None, wz(5, y(3))), None)), (3, 4)
    direct = cell_tree(0, j % 4, j >= 4, 4, 5, 5)[1]
    return xx(2, yy(3, direct, x(k)), None), (2,)


def split_actor(t, j):
    if j != 3:
        return xx(5, t, None), (5,)
    v = place(t, [0, 1, 2, 5, 3, 4])
    e = y(4, x(3))
    return xx(4, change(v, x(4, e), e), xx(5, e, None)), (4, 5)


def actor_bits(t, name, s, p, u):
    def choose(j):
        v = x(1) if s[j] else y(0, x(1))
        z = (yy(4, y(0, x(1)), x(1)), x(1), y(0, x(1)))[u[j]]
        return xx(3, y(3, v), z)
    h = t[2]
    if name == 'K':
        h = yy(2, *(x(1) if v else wz(4) for v in p))
    return xx(2, yy(2, choose(0), choose(1)), h)


def wa(i):
    k = 1-i
    fixed = group(lambda a, z: not right_x(a) and not left_z(z) and at_a(i, a, z))
    tests = group(lambda a, z: heading(a) == 'l' and left_z(z))
    rows = frozenset(r for r in tests if before_a(i, *r))
    yield 'I', fixed | rows, xx(2, b_arm(i), None), (2,)
    for j in range(8):
        plan = (('S', j, 0), ('S', 0, 0))
        rows = frozenset(r for r in tests if admit_z(r, plan))
        yield 'S', fixed | rows, *split_s(j, k)
    for name in 'JKR':
        for j in range(4 if name == 'R' else 1):
            plan = (('R', j, 0) if name == 'R' else name), ('S', 0, 0)
            rows = frozenset(r for r in tests if (
                after_j(i, *r) if name == 'J' else admit_z(r, plan)))
            t = place(build_z(plan)[1], [k, 2, 3, 4, 5])
            if i:
                yield name, fixed | rows, *split_actor(t, j)
                continue
            for s in product(range(2), repeat=2):
                for p in product(range(2), repeat=2) if name == 'K' else [(1, 1)]:
                    for u in product(range(3), repeat=2) if name == 'K' else [(0, 0)]:
                        ok = frozenset(r for r in rows if compatible(*r, name, s, p, u))
                        h = actor_bits(t, name, s, p, u)
                        yield name, fixed | ok, *split_actor(h, j)


def ua(i):
    fixed = group(lambda a, z: right_x(a) and not left_z(z) and at_a(i, a, z))
    tests = group(lambda a, z: right_x(a) and left_z(z) and ok_old(i, a, z))
    for j in range(4):
        ok = frozenset((a, z) for a, z in tests if heading(z) == 'l' and
                       accepts(j, label(a), label(z)))
        yield 'S', j, fixed | ok
    yield 'T', 0, fixed | frozenset(r for r in tests if before_a(i, *r))
    ok = frozenset((a, z) for a, z in tests if label(a) != 'd' and
                   (z != '!l' or label(a) in ('pt' if i else 'p')))
    yield 'A', 0, fixed | ok
    if i:
        return
    for bits in range(16):
        def allow(a, z):
            if label(a) in 'cd' or (z == '!l' and label(a) not in 'pt'):
                return False
            if label(a) != 't' or z.lstrip('*') not in ('!l', 'l!r'):
                return True
            j = subtype(reflected((a,))[0]) ^ 1
            return (z == '!l') == bool((bits >> j) & 1)
        yield 'B', bits, fixed | frozenset(r for r in tests if allow(*r))


def ua_tree(i, name, j, selectors):
    k = 1-i
    rest = [z for z in range(2, 6) if z not in selectors]
    if name == 'B':
        vs = [x(k) if (j >> b) & 1 else y(i, x(k)) for b in range(4)]
        w = rest[-1]
        return xx(w, yy(w, *vs[2:]), yy(w, *vs[:2]))
    if name in 'AT':
        return a_arm(i) if name == 'A' else b_arm(i)
    assert name == 'S' and (len(rest) == 3 or j != 3)
    h, z = rest[:2]
    n = place(cell_tree(0, j, False, i, z, rest[-1])[0], reverse=(True, False))
    return yy(h, n, x(k))


def route(selectors, v):
    for index in reversed(selectors):
        v = xx(index, None, v)
    return v


def double_three(i, t):
    post = xx(4, y(2), y(i))
    v = yy(3, x(3, post), wx(4, yy(5, x(3), x(1-i))))
    return xx(2, t[1][1], v)


def ca():
    for i in (0, 1):
        us = list(ua(i))
        for w, rows, t, selectors in wa(i):
            for name, j, other in us:
                if name == w == 'S':
                    continue  # no H here, use TA
                if name == 'S' and j == 3 and selectors == (4, 5):
                    v = double_three(i, t)
                    yield 'CA', [(top(i, v, a_arm(i)), rows | other)]
                else:
                    r = route(selectors, ua_tree(i, name, j, selectors))
                    yield 'CA', [(top(i, t, a_arm(i)), rows),
                                 (top(i, r, a_arm(i)), other)]


def cb():
    # V can only be on B. It has to arrive with Z=s.
    lead = group(lambda a, z: a == '!l' and heading(z) == 'r' and label(z) == 's')
    ws, us = [], []
    for p in prefix_z():
        if p[1] != 'I':
            continue
        rows = group(lambda a, z: heading(a) == 'l' and admit_z((a, z), p))
        _, tree = left(('Z', p, build_z(p), None), 0)
        if p[0] == ('S', 3, 3):
            tree = change(tree, wz(4, y(2)), wz(3, y(2)))
        v = xx(4, tree[1][1][1], tree[1][2])
        ws.append((form(p[0]), top(0, v, b_arm(0)), rows | lead))
    for p, old, bits in prefix_u():
        if old or p[0] != 'T':
            continue
        rows = group(lambda a, z: right_x(a) and admit_u(
            reflected((a, z)), p, 0, bits))
        t = place(build_u(p, old, bits), reverse=(True, True))[1][1]
        if long_arm(p[1]):
            t = place(t, [0, 1, 3, 2, 5])
            t = change(t, wx(5, x(1)), wx(2, x(1)))
            end = y(5, x(2))
            t = change(t, x(5, end), end)
            v = xx(4, None, xx(5, yy(3, end, None), t))
        else:
            v = xx(4, None, xx(5, None, place(t, [0, 1, 2, 3, 3])))
        us.append((form(p[1]), top(0, v, b_arm(0)), rows))
    for (w, t, rows), (u, v, other) in product(ws, us):
        if w == u == 'S':
            continue
        yield 'CB', [(t, rows), (v, other)]


def both_three(i, f, g):
    # Z direction right. Distinguish the two second mates at y_5.
    k = 1-i
    z = yy(5, x(k), x(2))

    def end(j, q):
        return (x(j), x(j, y(i)), y(i, x(j)), y(3, x(j)))[q]

    a = xx(4, y(4, z), z)
    q = xx(4, wz(5, y(3)), yy(5, end(k, f), end(2, g)))
    return yy(2, xx(3, y(3, a), q), x(2, y(i)))


def alternate_three(f, g):
    v = yy(3, xx(4, y(4, yy(5, x(1), x(3))), wz(5, y(4))), x(3, y(0)))
    e = finish(f, lambda t=None: y(0, t), lambda t=None: x(1, t), lambda t: wx(4, t))
    n = place(cell_tree(1, g, False, 0, 4, 5)[0], reverse=(True, False))
    return xx(2, v, yy(3, e, n))


def open_arrival(long, t):
    return yy(4, yy(5, t, None) if long else t, None)


def bt():
    base = group(lambda a, z: z == '!l')
    choices = {}
    for j in range(4):
        direct = group(lambda a, z: (
            heading(a) == heading(z) == 'l' and accepts(j, label(z), label(a)))
            or (a == '!l' and heading(z) == 'l' and label(z) == 's'))
        for f in (1, 2, 3):
            incoming = group(lambda a, z: right_x(a) and heading(z) == 'l' and
                             accepts(f, label(a), label(z)))
            choices[j, f] = base | direct | incoming
    for p in ('J', 'K'):
        choices[p] = base | vertical(0, 0)[p][0]
    for o, (tail, t) in vertical(0, 1).items():
        long = long_arm(o)
        v = vertical_tree(0, 1, o, t, None)
        for p, rows in choices.items():
            if long and p[0] == 3:
                fn = (both_three(0, p[1], o[2]) if form(o) == 'R'
                      else alternate_three(p[1], o[2]))
                yield 'BT', [(top(0, b_arm(0), fn), rows | tail)]
                continue
            if p in ('J', 'K'):
                u = a_arm(0) if p == 'J' else b_arm(0)
            else:
                j, f = p
                d = cell_tree(0, j, True, 1, 3, 5)[0]
                e = finish(f, lambda t=None: y(0, t), lambda t=None: x(1, t),
                           lambda t: wx(3, t))
                u = xx(2, d, e)
            yield 'BT', [(top(0, b_arm(0), open_arrival(long, u)), rows),
                         (top(0, None, v), tail)]


def cw(i):
    for p in prefix_z():
        if form(p[1]) != 'S' or p[1][1] != 0:
            continue
        rows = group(lambda a, z: heading(a) == 'l' and left_z(z)
                     and admit_z((a, z), p))
        _, t, right = build_z(p)
        k = 1-i
        j = form(p[0])
        if j == 'S':
            t = place(t[1], [k, None, 3, 4, 5])
        elif j == 'R':
            t = place((2, t[1], t[2][1]), [k, 3, None, 4, 5])
        else:
            t = place(t, [k, 3, 4, 4, 5])
        yield j, p[1][2], rows, t, right[1]


def cu(i):
    for p, old, bits in prefix_u():
        if p[0][:2] != ('S', 0) or old != i:
            continue
        if i and p[1] != 'A':
            continue
        rows = group(lambda a, z: right_x(a) and left_z(z)
                     and admit_u(reflected((a, z)), p, i, bits))
        _, t, right = place(build_u(p, old, bits), reverse=(True, True))[1]
        if form(p[1]) == 'S':
            t = t[1]
        yield form(p[1]), p[0][2], rows, t, right[1]


def ct():
    for i in (0, 1):
        for o, (tail, d) in vertical(i, 1).items():
            if form(o) == 'S':
                continue
            long = long_arm(o)
            v = vertical_tree(i, 1, o, d, None)
            for w, u in product(cw(i), cu(i)):
                name, f, rows, l, inc = w
                other, g, tests, h, incoming = u
                if name == other == 'S':
                    continue
                if long and f == 3:
                    r = both_three(i, g, o[2])
                    t = top(i, xx(2, l, h), r, 'mix')
                    yield 'CT', [(t, rows | tests | tail)]
                    continue
                wa_part = xx(2, place(inc, [1-i, None, 3, None, 5]), None)
                ua_part = xx(2, None, place(incoming, [0, 1, 2, 3, 3]))
                w0 = top(i, xx(2, l, None), open_arrival(long, wa_part), 'mix')
                u0 = top(i, xx(2, None, h), open_arrival(long, ua_part), 'mix')
                v0 = top(i, xx(2, None, h) if i else None, v, 'mix')
                yield 'CT', [(w0, rows), (u0, tests), (v0, tail)]


def restore(rows):
    more = {(a, '!lr') for a, z in rows if z == '!l' and (a, '!r') in rows}
    more |= {('!lr', z) for a, z in rows if a == '!l' and ('!r', z) in rows}
    return rows | more


def verify():
    assert len(DOMAIN) == 1100 and len(EXTRA) == 416 and not (DOMAIN & EXTRA)
    plans, factors, hits = Counter(), Counter(), Counter()
    samples = Counter()
    seen, covered = set(), set()
    for g in (simple, ta, ca, cb, bt, ct):
        for name, parts in g():
            merged, admitted = None, EXTRA
            for t, rows in parts:
                i = t[0]//2
                extra = xx(i, y(1-i), t[2])
                for key, term, group_rows in (
                        ('extra', extra, EXTRA), (name, t, rows)):
                    merged = overlay(merged, term)
                    admitted |= group_rows
                    if (key, term, group_rows) not in seen:
                        seen.add((key, term, group_rows))
                        factors[key] += 1
                        hits[key] += verify_rows(term, group_rows)
            body(merged)
            plans[name] += 1
            if plans[name] == 1:
                samples[name] += verify_rows(merged, restore(admitted))
            covered.update(admitted)
    assert covered == DOMAIN | EXTRA
    assert (sum(plans.values()), sum(factors.values()), sum(hits.values()),
            sum(samples.values())) == (7280, 726, 366626, 11454)
    for name in factors:
        print(name, plans[name], factors[name], hits[name], samples[name])
    print('plans, factors, typed hits, sample hits, union before restoration',
          sum(plans.values()), sum(factors.values()), sum(hits.values()),
          sum(samples.values()), len(covered))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    verify()
