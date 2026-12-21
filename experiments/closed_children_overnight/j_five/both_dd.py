"""Section 23.3. Both second slots fresh, construction for the young case.

Each part is a y_1 subtree with holes filled by b. Work at true directions
x left and y left. Reflect the y turns of a part for the other y direction,
and the x turns for the other x direction. Check all compatible opposite
parts by typed observations at the root. Plan selection, filling, and the
case of two leading directions in a single reading are proved in the paper.
Python 3.9+, without -O.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from both_chains import GUARDS, cases, gate
from both_cross import compatible, detail, label
from both_fixed import (M, admit_z, build_u, build_z, cell_tree, finish, form,
                        prefix_z, wz, x, y)
from both_fresh import heading
from both_id import (a_arm, actor_bits, alternate_three, b_arm, both_three, cw,
                     double_three, long_arm, open_arrival, restore, route,
                     split_actor, ua_tree, vertical, vertical_tree)
from both_merge import (argument, body, change, left, overlay, place, reflected,
                        verify_rows, xx, yy)
from both_projection import arms, observe
from bounded_returns import G, I, P, arrow, b, fst, g, lam, normal, o, p, snd, validate
from lists_prepare import check, replace
from prefix_three import emit, witness
from uniform import const


def cell():
    for a, z in cases():
        if heading(a) not in ('l', '!l') or heading(z) not in ('l', '!l'):
            continue
        if a == z == '!l':
            continue
        if a.lstrip('*') in GUARDS or z.lstrip('*') in GUARDS:
            yield a, z


ROWS = tuple(cell())
EXTRA = frozenset((a, z) for a, z in cases()
                  if a == '!' or (heading(a) in ('l', 'r') and z == '!'))


def mask(test):
    return sum(1 << j for j, r in enumerate(ROWS) if test(*r))


ORD = mask(lambda a, z: heading(a) == heading(z) == 'l')
SQUARE = mask(lambda a, z: label(a) in M and label(z) in M)
H = mask(lambda a, z: z == '!l')
V = mask(lambda a, z: a == '!l')
PLUS = H & mask(lambda a, z: detail(a) == '+')
VS = V & mask(lambda a, z: label(z) == 's')
SPECIAL = [mask(lambda a, z: a.lstrip('*') == '@l'+j and z.lstrip('*') == 'l!r')
           for j in 'lr']
A, B = a_arm(0), b_arm(0)


def flip(t):
    return place(t, reverse=(False, True))


class Part(NamedTuple):
    name: str
    send: str
    receive: str
    f: int
    rows: int
    tree: tuple
    bits: tuple = ()


def recipient(p):
    return p.receive, p.f


def pair(a, c):
    # c is rendered in the opposite y direction.
    body(xx(0, overlay(a.tree, flip(c.tree)), None))
    return a, c


def immediate(t):
    return Part('A', 'I', 'I', 0, PLUS | V | ORD, t)


@lru_cache(None)
def direct(opt):
    if form(opt) in 'IJ':
        return V | ORD
    return mask(lambda a, z: z != '!l' and admit_z((z, a), (opt, 'I')))


def test_t(opt, t):
    name = form(opt)
    return Part('T', name, name, opt[2] if name in 'RS' else 0,
                direct(opt), flip(t))


def simple():
    a = immediate(y(1, A))
    yield 'AA', pair(a, a)
    t = yy(1, B, A)
    yield 'BA', pair(Part('BA', 'J', 'J', 0, H | V | ORD, t), immediate(flip(t)))
    e = Part('BB', 'K', 'K', 0, H | direct('K'), y(1, B))
    yield 'BB', pair(e, e)
    ts = []
    for opt, (_, v) in vertical(0, 1).items():
        u = vertical_tree(0, 1, opt, v, None)
        side = test_t(opt, yy(1, None, u))
        ts.append(side)
        t = yy(1, A, vertical_tree(0, 1, opt, v, x(1)))
        yield 'AT', pair(immediate(t), side)
    for a, c in product(ts, repeat=2):
        if a.receive != 'S' or c.receive != 'S':
            yield 'TT', pair(a, c)


def bt():
    for opt, (_, v) in vertical(0, 1).items():
        long = long_arm(opt)
        t = vertical_tree(0, 1, opt, v, None)
        side = test_t(opt, yy(1, None, t))
        for name, subtree in (('J', A), ('K', B)):
            p = Part('BT', name, name, 0, H | direct(name),
                     yy(1, B, open_arrival(long, subtree)))
            yield 'BT', pair(p, side)
        for j, f in product(range(4), (1, 2, 3)):
            rows = H | direct(('R', j, f))
            if j == 3 and long:
                v = (both_three(0, f, opt[2]) if form(opt) == 'R'
                     else alternate_three(f, opt[2]))
                t = yy(1, B, v)
                yield 'BT', pair(Part('BT', 'R', 'R', f, rows, t), test_t(opt, t))
            else:
                l = cell_tree(0, j, True, 1, 3, 5)[0]
                r = finish(f, lambda h=None: y(0, h), lambda h=None: x(1, h),
                           lambda h: x(3, y(3, h)))
                t = yy(1, B, open_arrival(long, xx(2, l, r)))
                yield 'BT', pair(Part('BT', 'R', 'R', f, rows, t), side)


def ct():
    # Recover the direct cell and its arrival part on the C side.
    for opt, (_, v) in vertical(0, 1).items():
        if form(opt) == 'S':
            continue
        long = long_arm(opt)
        u = vertical_tree(0, 1, opt, v, None)
        for name, h, rows, l, inc in cw(0):
            if name == 'S':
                continue
            direct_rows = mask(lambda a, z: (a, z) in rows)
            for f in range(4):
                plan = (('S', 0, 0), ('S', f, 0))
                base = place(build_u(plan, 0, 15), reverse=(True, True))[1]
                other = base[1][1]
                if long and h == 3:
                    t = yy(1, xx(2, l, other), both_three(0, 0, opt[2]))
                    side = test_t(opt, t)
                else:
                    on_left = place(inc, [1, None, 3, None, 5])
                    on_right = place(base[2][1], [0, 1, 2, 3, 3])
                    r = open_arrival(long, xx(2, on_left, on_right))
                    t = yy(1, xx(2, l, other), r)
                    side = test_t(opt, yy(1, None, u))
                yield 'CT', pair(Part('CT', 'S', 'S', f, direct_rows, t), side)


def cb():
    for w in prefix_z():
        if w[1] != 'I' or form(w[0]) == 'S':
            continue
        rows = mask(lambda a, z: a != '!l' and admit_z((a, z), w))
        base = mask(lambda a, z: a != '!l' and admit_z((a, reflected((z,))[0]), w))
        _, tree = left(('Z', w, build_z(w), None), 0)
        u = xx(4, tree[1][1][1], tree[1][2])
        for j, f in product(range(4), (1, 2, 3)):
            second = ('T', ('S', j, f))
            t = place(build_u(second, 0, 15), reverse=(True, True))[1][1]
            if j == 3:
                t = place(t, [0, 1, 3, 2, 5])
                t = change(t, x(5, y(5, x(1))), x(2, y(2, x(1))))
                end = y(5, x(2))
                t = change(t, x(5, end), end)
                v = xx(4, None, xx(5, yy(3, end, None), t))
            else:
                v = xx(4, None, xx(5, None, place(t, [0, 1, 2, 3, 3])))
            t = yy(1, overlay(u, v), B)
            yield 'CB', pair(Part('CB', 'S', 'S', j, rows, t),
                             Part('BC', 'R', 'R', f, base | VS, flip(t)))


def at_j(a, z):
    m, n = label(a), label(z)
    if z == '!l':
        return m in 'despt'
    if m not in M:
        return m in 'hs'
    if m == 'c':
        return detail(z) == '+'
    if n not in M:
        return n in 'hs'
    return n != 'c' or detail(a) == '@'


def active():
    yield 'I', 0, H | ORD, xx(2, B, None), (2,), ()
    for name in 'JKR':
        for j in range(4 if name == 'R' else 1):
            opt = ('R', j, 0) if name == 'R' else name
            plan = (opt, ('S', 0, 0))
            base = mask(lambda a, z: a != '!l' and (
                at_j(a, z) if name == 'J' else admit_z((a, z), plan)))
            t = place(build_z(plan)[1], [1, 2, 3, 4, 5])
            options = list(product(range(2), repeat=2))
            for s in options:
                for p, u in product(options, repeat=2) if name == 'K' else [((1, 1), (0, 0))]:
                    keep = base & mask(lambda a, z: compatible(a, z, name, s, p, u))
                    sub = actor_bits(t, name, s, p, u)
                    yield name, j, keep, *split_actor(sub, j), (u if name == 'K' else ())


def ca():
    for name, j, rows, t, sel, bits in active():
        send = 'J' if name in 'IJ' else 'S'
        for f in range(4):
            if f <= 1 and name in 'KR' and j == 0:
                # Keep the fifth index free for a fresh y-first test.
                # Move the selector to the right child of x_2.
                h = change(t[1], yy(4, A, x(1)), yy(4, wz(5), x(1)))
                second = h[2] if name == 'K' else place(h[2], [0, 1, 2, 4, 5])
                incoming = place(ua_tree(0, 'S', f, (5,)), [0, 1, 4, 5, 5])
                r = xx(2, h[1], xx(3, second, incoming))
            elif f == 3 and sel == (4, 5):
                r = double_three(0, t)
            else:
                r = overlay(t, route(sel, ua_tree(0, 'S', f, sel)))
            v = yy(1, r, A)
            yield 'CA', pair(Part('CA'+name, send, 'S', f, rows, v, bits),
                             immediate(flip(v)))


# Conditions on the pairing at one true Z direction.
@lru_cache(None)
def arrivals(send, rec):
    name, f = rec
    if send not in 'IJ':
        return (ORD | H | V) if f == int(name == 'R') else 0
    if name == 'R' and not 1 <= f <= (3 if send == 'I' else 2):
        return 0
    if name == 'S' and send == 'J' and f > 1:
        return 0
    target = (name, 0, f) if name in 'RS' else name
    return mask(lambda a, z: z == '!l' or admit_z((z, a), (send, target)))


def need(p, rec):
    test = arrivals(p.send, rec)
    if not test:
        return 0
    if p.name == 'CAJ':
        test |= (ORD | H) & ~SQUARE
    if p.name == 'CAK' and rec[0] in 'RJK':
        for bit, group in zip(p.bits, SPECIAL):
            if bit:
                test &= ~group
    return p.rows & test


# Three possibilities for the action on a fresh ground name.
MISS, HIT, ID = 0, 1, 2


def outcome(a, src, dst):
    q, l = src
    r, t = dst
    if a == '!l':
        return q == ID
    w = a.lstrip('*')
    if w[0] == '+':
        return l
    if w[0] == '@' and r == ID:
        return l
    if q != ID:
        return q == HIT
    if w == 'l!':
        return True
    if w == 'l!r':
        return r == ID
    if w == 'l-':
        return False
    if w.startswith('l+l'):
        return l
    if w.startswith('l+r'):
        return t
    if r != ID:
        return r == HIT
    if w == 'lr!':
        return True
    if w == 'lr-':
        return False
    assert w.startswith('lr+')
    return l if w[-2] == 'l' else t


@lru_cache(None)
def supply(row):
    term = argument(row)
    return lam([o, G], lambda z, h: replace(term, {b: z, g: h}))


def observations(t):
    # Only the projection named in this particular X can be needed.
    # Test the unary arm at a constant fresh name and at that projection.
    tree = body(t)
    typ = arrow(arrow(P, P, o), o)

    def term(s, z, v):
        def go(fs):
            if len(fs) == 6:
                return emit(tree, fs, z)
            return s(lam([P, P], lambda x, y: go(fs+((x, y),))))
        return go(((None, v),))

    arm = lam([typ, o, P], term)
    validate(arm, set())
    fresh = normal(lam([o, G, o], lambda z, h, p: p))
    hit = normal(lam([o, G, o], lambda z, h, p: h(I)))
    totals = Counter()
    masks = defaultdict(int)
    for i, row in enumerate(ROWS):
        a = row[0]
        u = supply(row)
        q = normal(lam([o, G, o], lambda z, h, p: arm(u(z, h), z, const(p))))
        tag = ID if q == fresh else HIT if q == hit else MISS
        proj = False
        totals['constant'] += 1
        if '+' in a or '@' in a:
            v = fst if a[-1] == 'l' else snd
            proj = normal(lam([o, G, o], lambda z, h, p: arm(u(z, h), z, v))) == hit
            totals['projection'] += 1
        masks[tag, proj] |= 1 << i
    return dict(masks), totals


@lru_cache(None)
def loses(src, dst):
    return mask(lambda a, z: not outcome(a, src, dst))


def choices():
    for generator in (simple, bt, ca, cb, ct):
        yield from generator()


def verify():
    count = Counter()
    groups = defaultdict(set)
    for name, parts in choices():
        for p in parts:
            groups[recipient(p)].add(p)
        count[name] += 1
    assert len(ROWS) == 347 and len(EXTRA) == 141
    assert sum(count.values()) == 3073
    print('pairs', dict(count))
    ps = set.union(*groups.values())
    print('parts', len(ps), 'trees', len({p.tree for p in ps}))
    outputs = {}
    receivers = defaultdict(lambda: defaultdict(int))
    tests = Counter()
    # Gather a union of the possible observations at each receiving label.
    for tree in {p.tree for p in ps}:
        for t in (tree, place(tree, reverse=(True, False))):
            if t not in outputs:
                outputs[t], total = observations(t)
                tests += total
    for rec, parts in groups.items():
        for p in parts:
            t = place(p.tree, reverse=(True, False))
            for state, bits in outputs[t].items():
                receivers[rec, p.send][state] |= bits
    print('typed arm tests', dict(tests))
    checked = 0
    covered = 0
    for p in ps:
        for (rec, back), states in receivers.items():
            rows = need(p, rec)
            if not rows or not arrivals(back, recipient(p)):
                continue
            fail = 0
            for src, keep in outputs[p.tree].items():
                for state, other in states.items():
                    fail |= rows & keep & other & loses(src, state)
            assert not fail, (p, rec, back, [r for i, r in enumerate(ROWS) if (fail >> i) & 1])
            checked += 1
            covered |= rows
    assert covered == ORD | H | V
    assert (checked, len(ps), len(outputs)) == (8205, 1313, 2608)
    assert tests == {'constant': 904976, 'projection': 344256}
    print('comparisons', checked, 'covered', len(ROWS))


def profiles():
    states = {}
    for term in arms(0):
        ident = observe(term(const(p)), 1)
        hit = observe(term(const(b)), 0)
        assert not (ident and hit)
        tag = ID if ident else HIT if hit else MISS
        states[term] = (tag, observe(term(fst), 0), observe(term(snd), 0))
    assert len(set(states.values())) == 9
    checks = 0
    for w in sorted({a.lstrip('*') for a, _ in ROWS}):
        test = gate(w)
        j = 2 if w[-1] == 'r' else 1
        for (left_arm, a), (right_arm, z) in product(states.items(), repeat=2):
            pred = outcome(w, (a[0], a[j]), (z[0], z[j]))
            check(test(left_arm, right_arm), 0, pred)
            checks += 1
    assert checks == 1458
    print('profile table', checks)


def turns(row, dx, dz):
    # An X reading uses y argument indices and conversely.
    def change_word(w, direction, index):
        def reverse(s):
            return s.translate(str.maketrans('lr', 'rl')).replace('!rl', '!lr')
        if '+' in w or '@' in w:
            return (reverse(w[:-1]) if direction else w[:-1]) + (
                reverse(w[-1]) if index else w[-1])
        return reverse(w) if direction else w
    a, z = row
    return change_word(a, dx, dz), change_word(z, dz, dx)


def concrete(a, c):
    def combine(v):
        return overlay(v[0].tree, flip(v[1].tree))
    t = xx(0, combine(a), place(combine(c), reverse=(True, False)))
    rules = set(EXTRA)
    for d, (p, q) in enumerate(zip(a, c)):
        for j, (s, u) in enumerate(((p, q), (q, p))):
            rows = need(s, recipient(u))
            assert rows
            rules.update(turns(row, j, d) for i, row in enumerate(ROWS) if rows >> i & 1)
    return verify_rows(t, restore(rules))


def controls():
    examples = {}
    for name, pair0 in choices():
        examples.setdefault(name, pair0)
    reference = examples['AA']
    total = sum(concrete(v, reference) for v in examples.values())
    assert (len(examples), total) == (9, 12457)
    print('full examples', len(examples), total)
    # Earlier x_0 is used by the other side as y_0 after a change.
    arm = xx(0, x(3, y(3, x(2))), y(0))
    reply = yy(0, x(2, y(1)), y(1))
    t = xx(1, yy(2, arm, y(1, x(2))), yy(2, reply, None))
    tests = [('*@lr', '!l'), ('@lr', 'l!r'), ('!l', 'r-'),
             ('!r', '*l+ll'), ('r-', 'l!')]
    assert verify_rows(t, tests, 4) == 5
    # Replacing the earlier x test by its direct child loses one hit.
    alt = xx(1, yy(2, arm[1], y(1, x(2))), yy(2, reply, None))
    u = witness(2, 4, body(alt, 4))
    check(u(argument(tests[1]), b), 0, False)
    print('earlier test', 5, 'deletion misses')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    profiles()
    controls()
    verify()
