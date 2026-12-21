"""One old and one young second block in (D9). Python 3.9+, no -O.

Use i=1, old k=0, young k=2. Work on the two columns separately.
A positive or negative index records the corresponding (L5) exit.
Index 0 is a regular pairing. A part is always in its local coordinates.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product

import both_dd as d
import both_id as old
import both_young as young
from both_certificate import add, cover
from both_distinct import (A0, E, GX, PADDING, XC, XL, XM, ZC, ZL, ZM,
                           assembly, decide, immediate, index, indexed, joined,
                           plain, plans, receive, shift, use_r)
from both_fixed import admit_z, wz, x, y
from both_merge import body, change, overlay, verify_rows, xx, yy
from both_young import BITS, tests, turn


def value(bits, j):
    return y(1) if bits >> j & 1 else y(0, y(1))


def line(bits, j, i):
    a, b = value(bits, j), value(bits, j+2)
    return a if a == b else yy(i, x(i, a), b)


def first(bits, i):
    return [line(bits, j, i) for j in range(2)]


def last(bits):
    return [value(bits, j) for j in (4, 5)]


def bb():
    for bits in range(64):
        def arm(values):
            return xx(2, *(yy(6, child, None) for child in values))
        t = yy(2, arm(first(bits, 4)), arm(last(bits)))
        rows = (d.H | d.direct('K')) & decide(bits)
        yield d.Part('BB', 'K', 'K', 0, rows, t, (bits,))


def prepare(t, bits=0):
    """R and S. Pretest before a bare exit, subject to the two s bits."""
    def go(u, path):
        if u is None:
            return None
        a, l, r = u
        if u == y(1):
            return y(0, u)
        if l == r == y(1):
            if a == 4 and path == (5,) and t[1] == u:
                return xx(2, *first(bits, 6))
            if (a == 6 and t[1][0] in (7, 11)
                    and path in ((5, 7), (5, 11, 7))):
                return xx(3, *first(bits, 6))
        return a, go(l, path+(a,)), go(r, path+(a,))
    return go(t, ())


def marked(mask):
    return mask & ~((ZC | (d.V & ZM)) & ~ZL)


def regular(p):
    t = p.tree

    def use(tree, filt=-1, bits=()):
        return p._replace(tree=tree, rows=p.rows & filt, bits=bits)

    if p.name == 'A':
        r = t[2]
        if r[0] == 4:
            r = x(2)
        elif r[0] == 11:
            r = yy(5, x(2) if r[1][0] == 4 else yy(6, x(2), None), None)
        yield use(yy(2, young.A, r), ~(XC & ~ZL))
        return
    if p.receive in 'RS':
        for b in range(4 if p.receive == 'R' else 1):
            yield use(prepare(t, b), decide(b), (b,))
        return
    if p.receive in 'IJ' and p.name == 'T':
        early = yy(2, yy(5, y(0, t[1][1]), t[1][2]), t[2])
        yield use(early, ~(d.V & ~ZL), ('early',))
    if p.receive == 'I':
        yield use(t, ~(XC & ~ZL))
        return
    if p.receive == 'J':
        i = 3 if p.name == 'T' else 2
        for b in range(4):
            v = change(t, x(i, y(1)), xx(i, value(b, 0), value(b, 1)))
            yield use(v, decide(b | 60) & ~(((XC & ZM) | E) & ~ZL), (b,))
            if p.name != 'BA':
                late = change(v, y(1, x(i)), y(0, y(1, x(i))))
                yield use(late, marked(decide(b)), (b, 'late'))
        return
    assert p.receive == 'K' and p.name != 'BB'
    for b in range(64):
        if p.name == 'T':
            v = yy(3, xx(3, *first(b, 4)), xx(3, *last(b)))
            u = yy(2, yy(5, v, t[1][2]), t[2])
        else:
            r = change(t[2], x(2, y(1)), xx(2, *last(b)))
            u = yy(2, xx(2, *first(b, 4)), r)
        yield use(u, decide(b), (b,))


def ca_normal():
    for _, (q, a) in d.ca():
        v = place_young(q)
        t, rows = v.tree, v.rows
        if q.name in ('CAI', 'CAJ'):
            rows &= ~(((XC & ZM) | E) & ~ZL)
        if q.name == 'CAI':
            t = change(t, x(2, y(1)), x(2, y(0, y(1))))
        if q.name == 'CAK':
            for forced, group in zip(q.bits, d.SPECIAL):
                if forced:
                    rows &= ~(group & ~ZL)
        yield v._replace(tree=t, rows=rows), a._replace(
            rows=a.rows & ~(XC & ~ZL), tree=turn(t, dz=1))


@lru_cache(None)
def marked_k(w, active):
    def accept(a, z):
        if a != '!l' and admit_z((a, z), ('K', ('S', 0, 0))):
            return young.compatible(a, z, 'K', w.s, w.p, w.h)
        return False
    rows = d.mask(accept)
    for j in range(2):
        if active[j]:
            rows &= ~(d.H & GX[2+j] & ~XL)
    return rows


def two_exits(w, t, active):
    def back(j):
        if active[j]:
            return xx(0, x(2), y(0))
        return x(2) if w.h[j] else yy(5, wz(0), x(2))

    left = t[1][1][1]
    modified = yy(3, *(xx(4, left[1+j][1], back(j)) for j in range(2)))
    u = change(t, left, modified)
    right = yy(1, *(t[2][1+j] if active[j] else x(2) for j in range(2)))
    return yy(2, u[1], right)


def ca_meeting():
    for w0, f in product(young.senders(), range(4)):
        if w0.name == 'K':
            # Reuse only one base choice for each s,p.
            if w0.h != (1, 1):
                continue
            params = [(w0._replace(h=h), m) for h, m in product(BITS, repeat=2)
                      if any(m) and all(x <= y for x, y in zip(m, h))]
        else:
            params = [(w0, 0), (w0, 1)]
        for w, m in params:
            if w.name == 'K':
                t = two_exits(w, young.left_tree(w, f, 0), m)
                rows = marked_k(w, m)
                send = 'S'
            else:
                t = young.left_tree(w, f, m)
                rows = young.sender_rows(w, m, False)
                if not m:
                    rows |= d.SPECIAL[0]
                send = 'J'
            c = d.Part('CA'+w.name, send, 'S', f, rows, t, (w, m))
            other = young.neighbor_rows(w) & ~(XC & ~ZL)
            yield c, d.Part('A', 'I', 'I', 0, other, turn(t, dz=1))


@lru_cache(None)
def young_rows(q, rec):
    if not q.bits or not isinstance(q.bits[0], young.Left):
        return d.need(q, rec)
    if not d.arrivals(q.send, rec):
        return 0
    label, f = rec
    w, m = q.bits
    rows = q.rows
    if w.name != 'K':
        if label == 'S' and f != m:
            return 0
        if label in 'JKR':
            rows &= ~d.SPECIAL[0]
    else:
        for j, active in enumerate(m):
            if w.h[j]:
                if not active:
                    rows &= ~(d.SPECIAL[j] & ~ZL)
                if label in 'RJK' and (not j or not active):
                    rows &= ~d.SPECIAL[j]
    return rows


def end(j, i=4):
    return (None, A0, x(0, y(1)), wz(i, y(1)))[j]


def contains(t, u):
    return t is not None and (t == u or contains(t[1], u) or contains(t[2], u))


def detour(t, j):
    if not t:
        return None
    for i in range(2, 7):
        if t == y(1, wz(i)):
            return end(j, i)
    if t == y(0, y(1, wz(4))):
        return end(j)
    return t[0], detour(t[1], j), detour(t[2], j)


def receiving(q, ca=False):
    """Use this part when an old C is in the same column."""
    t = q.tree
    if q.receive == 'S' and not q.f:
        for j in range(1, 4):
            if q.name == 'T' and contains(t, y(3, y(1, wz(4)))):
                w = t[1]
                u = yy(2, yy(5, yy(0, w[1], end(j)), w[2]), t[2])
            else:
                u = detour(t, j)
            yield j, q._replace(tree=u)
    elif q.name == 'A':
        if ca:
            def child(u):
                return xx(3, u[1] if u[0] == 6 else x(2), x(0))
            u = yy(1, child(t[1][1]), child(t[1][2]))
        else:
            u = y(1, xx(3, x(2), yy(4, x(0), x(2))))
        yield 1, q._replace(tree=yy(2, u, t[2]))
    elif q.receive == 'I':
        a = y(1, wz(4))
        assert contains(t, a)
        yield 1, q._replace(tree=change(t, a, y(1, xx(3, wz(4), x(0)))))
    elif q.receive in 'RJK' and q.f < 3:
        j = 3 if q.receive == 'K' or (q.receive == 'R' and q.f == 1) else 1
        yield -j, q


def times(p):
    """Early and late choices for a receiving comparison in (L5)."""
    t = p.tree
    if p.name == 'T' and p.receive in 'IRJK' and p.f <= 1:
        w = t[1]
        assert w[0] in (7, 11)
        for j in (1, 2, 3):
            h = (w[0], yy(0, w[1], end(j)), prepare(w[2]))
            tree = yy(2, h, prepare(t[2]))
            yield j, p._replace(tree=tree, rows=p.rows & ~(d.V & ~ZL), bits=('early', j))
    if p.name in ('T', 'BT') and p.receive in 'JK':
        i = 3 if p.name == 'T' else 2
        d0 = y(1, x(i)) if p.receive == 'J' else x(i, y(1))
        for j, b in product((1, 3), range(4)):
            v = yy(0, d0, y(1, x(i)) if j == 1 else x(i, y(1)))
            head = xx(i, *first(b, 4))
            if i == 3:
                tree = yy(2, yy(5, yy(3, head, v), None), None)
            else:
                tree = yy(2, head, change(t[2], d0, v))
            yield -j, p._replace(tree=tree, rows=p.rows & marked(decide(b)),
                                  bits=('late', j, b))


def old_c():
    """Set the arriving part of the old C and the exit to the adjacent A."""
    for p in plans():
        t = p.tree[1]
        if p.name == 'OR' and p.bits == (3,):
            if p.f == 3:
                w = next(u for k, _, u, s in old.wa(1) if k == 'R' and s == (4, 5))
                e = turn(d.cell_tree(0, 3, False, 1, 3, 6)[0], dx=1)
                t = xx(4, w[1], xx(5, w[2][1], yy(2, e, A0)))
            else:
                u = t[2][2]
                t = xx(4, t[1], xx(5, t[2][1], (u[0], u[1], A0)))
        else:
            u = t[2]
            t = (t[0], t[1], (u[0], u[1], A0))
        yield p._replace(tree=yy(0, t, A0))


def old_k(p):
    for b in range(16):
        def out(j):
            return x(0) if b >> j & 1 else wz(4)
        left = yy(2, *(xx(3, y(3, x(0)), out(j)) for j in (0, 1)))
        tree = change(p.tree, x(2, y(2, x(0))), xx(2, left, yy(2, out(2), out(3))))
        rows = p.rows
        for j, group in enumerate(GX[2:]):
            rows &= ~(group & (ZC if b >> j & 1 else d.H))
        yield p._replace(rows=rows, tree=tree, bits=(b,))


@lru_cache(None)
def older_for(code):
    v = []
    for p in old_c():
        if p.name in ('OI', 'OJ'):
            if index(p) == abs(code):
                rows = p.rows & ~(XM & ZC) if code < 0 else p.rows
                v.append(p._replace(rows=rows))
        elif code < 0:
            for r in old_k(p) if p.name == 'OK' else [use_r(p)]:
                exit_a = xx(3, xx(4, y(4, x(0)), yy(5, x(0), wz(6))), x(0))
                v.append(r._replace(tree=yy(0, r.tree[1], y(1, exit_a))))
        elif code == 1:
            v.append(p)
    assert v
    return tuple(v)


def unite(t, u, priority):
    """Resolve a shared exit before checking the two resulting parts."""
    if t == u or u is None:
        return t
    if t is None:
        return u
    if t == y(0, y(1)) and u[0] == 13:
        return u
    if u == y(0, y(1)) and t[0] == 13:
        return t
    if t[0] != u[0]:
        assert priority
        return t
    return t[0], unite(t[1], u[1], priority), unite(t[2], u[2], priority)


def restrict(t, full):
    if t is None:
        return None
    if t == full or t[0] != full[0]:
        return full
    return t[0], restrict(t[1], full[1]), restrict(t[2], full[2])


def adjusted(p, q, code):
    second = turn(q.tree, dz=1)
    full = unite(p.tree, second, bool(code))
    a, b = restrict(p.tree, full), restrict(second, full)
    assert overlay(a, b) == full
    return p._replace(tree=a), q._replace(tree=turn(b, dz=1))


def place_young(p):
    return shift(p, [1, 2, 3, 4, 5, 6])


@lru_cache(None)
def options(p):
    return tuple(regular(p))


@lru_cache(None)
def arrivals(p):
    return tuple((j, t) for q in options(p) for j, t in receiving(q)) + tuple(times(p))


def pairs():
    """At code 0 both columns are regular. Otherwise the first faces old C."""
    for make in (d.simple, d.bt, d.ct, d.cb):
        for kind, (p, q) in make():
            if kind == 'BB':
                continue
            p, q = place_young(p), place_young(q)
            for a, b in product(options(p), options(q)):
                yield kind, 0, *adjusted(a, b, 0)
            for s, t in ((p, q), (q, p)):
                for (j, a), b in product(arrivals(s), options(t)):
                    yield kind, j, *adjusted(a, b, j)
    for p, q in product(bb(), repeat=2):
        yield 'BB', 0, p, q
        yield 'BB', -3, p, q
    for make in (ca_normal, ca_meeting):
        for p, q in make():
            yield 'CA', 0, p, q
            for s, t in ((p, q), (q, p)):
                for j, v in receiving(s, ca=True):
                    yield 'CA', j, v, t._replace(tree=turn(v.tree, dz=1))


@lru_cache(None)
def flipped(t):
    return turn(t, dx=1)


def record(todo, p, q, special=False):
    a = p.rows if special else receive(p, q)
    b = young_rows(q, d.recipient(p))
    ok = indexed(q, p)
    if p.receive == 'S' and q.bits and isinstance(q.bits[0], young.Left):
        w, m = q.bits
        if w.name != 'K' and p.f != m:
            ok = False
    assert (b & PADDING) if ok else not b
    if a and b:
        add(todo, xx(1, p.tree, flipped(q.tree)), a, b)
        return 1
    return 0


# Columns 0, +1, +2, +3, -1, -3. Keep even symmetric placements.
SHAPES = {
    'AA': (1, 2, 0, 0, 0, 0),
    'BA': (4, 4, 0, 0, 4, 0),
    'BB': (4096, 0, 0, 0, 0, 4096),
    'AT': (155, 172, 15, 15, 33, 88),
    'TT': (23001, 4758, 4138, 4138, 10230, 27280),
    'BT': (18600, 2040, 1800, 1800, 8920, 24200),
    'CT': (5412, 1749, 1661, 1661, 1452, 3872),
    'CB': (720, 180, 180, 180, 240, 240),
    'CA': (852, 1065, 213, 213, 0, 0),
}
CODES = (1, 2, 3, -1, -3)


def example():
    """Adjacent A. Restore the two left turns, then change 0 or a fresh 3."""
    from bounded_returns import G, I, lam, normal, o
    from prefix_three import witness

    def observed(exit_tree):
        tree = xx(1, yy(0, yy(1, exit_tree, None), None), yy(2, y(1), None))
        answer = witness(2, 7, body(tree, 7))
        f = young.closed(('lr+ll', 'l!r'))
        return normal(lam([o, G], lambda b, g: answer(f(b, g), b)))

    miss = normal(lam([o, G], lambda b, g: g(lam([o], lambda p: b))))
    hit = normal(lam([o, G], lambda b, g: g(I)))
    assert observed(x(0)) == miss and observed(wz(3)) == hit
    print('adjacent A: one expected miss and one expected hit')


def whole(examples):
    """One actual joined tree per young shape and exit, in both columns."""
    hits = 0
    for (name, j), (a, b) in examples.items():
        # An ordinary old AA provides I transfers in both columns.
        if not j:
            _, p, q = next(plain())
            choices = [(p, q)]
        else:
            choices = [(p, immediate(turn(p.tree, dz=1))) for p in older_for(j)]
        for p, q in choices:
            l = p.rows if j else receive(p, a)
            r = young_rows(a, d.recipient(p))
            u = receive(q, b)
            v = young_rows(b, d.recipient(q))
            if all((l, r, u, v)):
                rows = tests(l) | tests(r, 1) | tests(u, 0, 1) | tests(v, 1, 1)
                tree = assembly(1, joined(p, q), joined(a, b))
                hits += verify_rows(tree, old.restore(d.EXTRA | rows), 7)
                break
        else:
            raise AssertionError((name, j, a.name, b.name))
    print('whole examples and hits', len(examples), hits, flush=True)
    return len(examples), hits


def collect():
    regular_pair, adjacent, active = {}, {}, {}
    examples, count, shapes = {}, Counter(), Counter()
    for name, j, a, b in pairs():
        body(xx(1, None, joined(a, b)), 7)
        if j:
            active[j, a] = None
            adjacent[j, b] = None
            count['special joins'] += 1
        else:
            regular_pair[a] = regular_pair[b] = None
            count['regular joins'] += 1
        shapes[name, j] += 1
        examples.setdefault((name, j), (a, b))

    assert shapes == Counter({(name, j): n for name, row in SHAPES.items()
                              for j, n in zip((0, *CODES), row) if n})
    assert [len(older_for(j)) for j in CODES] == [28, 8, 8, 88, 88]
    assert whole(examples) == (41, 51969)
    normal = {}
    for _, p, q in plain():
        body(xx(1, joined(p, q), None), 7)
        normal[p] = normal[q] = None
    todo = defaultdict(int)
    for p, q in product(normal, regular_pair):
        count['regular'] += record(todo, p, q)
    for (j, q) in active:
        for p in older_for(j):
            count['special'] += record(todo, p, q, True)
    other = defaultdict(dict)
    for j in CODES:
        for p in older_for(j):
            body(xx(1, p.tree, None), 7)
            other[j][immediate(turn(p.tree, dz=1))] = None
    for j, q in adjacent:
        for p in other[j]:
            count['adjacent'] += record(todo, p, q)
    sizes = len(normal), len(regular_pair), len(active), sum(map(len, other.values())), len(adjacent)
    assert sizes == (50, 4163, 3422, 220, 5302)
    print('parts', *sizes)
    print('choices', dict(count), flush=True)
    return count, todo


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    example()
    totals, required = collect()
    assert totals == {'regular joins': 52841, 'special joins': 106639,
                      'regular': 73580, 'special': 55902, 'adjacent': 216716}
    assert cover(required) == (293538, 628, 152011560, 8352, 115386)
