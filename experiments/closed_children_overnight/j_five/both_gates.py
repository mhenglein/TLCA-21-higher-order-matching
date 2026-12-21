"""Five distinguished blocks. Positive tests with both turns in Section 23.3.

Local S and I trees are reflected in x and y. Hence x_i on the left,
y_k on the left is the empty entry, and the leftmost path must be
available to the next group. Python 3.9+, without -O.
"""
from collections import Counter
from itertools import product

import both_cross as c
import both_fresh as f
import both_id as a
from both_chains import cases
from both_dd import EXTRA, turns
from both_fixed import (admit_u, admit_z, build_u, build_z, candidates,
                        form, prefix_u, prefix_z, x, y)
from both_merge import argument, body, overlay, place, reflected, verify_rows, xx, yy
from both_seven import seven
from bounded_returns import b, g, validate
from lists_prepare import read, replace
from prefix_three import witness
from support import exact


def retain(rows):
    # The original root has its D side on the right, with no direct
    # right-right request. Here we exchange both directions.
    return frozenset((v, w) for v, w in rows
                     if a.right_x(v) or not a.left_z(w))


def free_path(t):
    path = []
    while t is not None:
        slot, t, _ = t
        path.append(slot // 2)
    assert len(set(path)) == len(path) and max(path) < 4, path
    return tuple(path)


def cut(t, n):
    if n == 0:
        return None
    h, l, r = t
    return h, cut(l, n-1), r


def s_cases():
    # Build the D-side factor including its arrivals on S.
    # No leading Z on D. Keep only the one direction that is used.
    for name, p, tree, rows in candidates():
        if name != 'Z' or p[0][:2] != ('S', 0) or form(p[1]) == 'S':
            continue
        t = f.one_fresh(f.orient(tree, 0), 0)
        active = frozenset(reflected(row) for row in f.oriented(rows, 0)
                           if f.heading(row[0]) in ('r', '!r'))
        yield 'S/plain', place(t, reverse=(True, True)), active

    # Otherwise just one H with a coincidence. The unused direction
    # of Z has no ordinary rows in its vertical plan. Set g=0 there.
    assert len(c.V[1]) == 19
    for g in (c.one, c.old_one):
        for j, (name, rows, t) in enumerate(g()):
            if list(c.V[1])[j % len(c.V[1])] != (('S', 0, 0), 0):
                continue
            t = place(t, reverse=(False, True))
            assert t[1][1][0] == 5
            keep = flip_y((row for row in rows if a.left_z(row[1])))
            yield 'S/'+name, cut(t, 3), keep


def flip_y(rows):
    return frozenset(turns(row, 0, 1) for row in rows)


def no_h():
    # Fixed ordinary Z. In the first direction keep only arrivals.
    side = []
    for d in (0, 1):
        col = []
        for name, p, t, rows in candidates():
            if name != 'Z' or p[1-d] != 'I':
                continue
            if (d == 0 and p[d][:2] != ('S', 0)
                    or d == 1 and form(p[d]) == 'S'):
                continue
            # The fixed orientation and variable readings exchange.
            q = f.orient(t, d)
            arm = place(q[1], [0, 2, 3, 4, 5])
            if not d:
                assert arm[0] == 4
                arm = cut(arm, 1)
            col.append((arm, retain(f.oriented(rows, d) & a.DOMAIN)))
        side.append(col)
    for (l, rows), (r, tail) in product(*side):
        yield 'I/plain', xx(0, yy(1, l, r), y(0, a.wz(3))), rows | tail


def ordinary_t():
    for i, j in product((0, 1), range(4)):
        o = ('S', 0, j)
        rows, v = a.vertical(i, 0)[o]
        ta = a.vertical_tree(i, 0, o, v, x(1-i))
        fixed = a.group(lambda u, z: not a.left_z(z) and a.at_a(i, u, z))
        yield 'I/TA', cut(a.top(i, ta, a.a_arm(i)), 4), retain(fixed | rows)

    # B with T. Exchange the y arms. The fresh y_4 moves to 3.
    # As in both_id.bt, the inner loop contains the twelve choices
    # (j,f) in product(range(4), (1,2,3)) followed by J and K.
    for j, (_, parts) in enumerate(a.bt()):
        o = list(a.vertical(0, 1))[j // 14]
        if o[:2] != ('S', 0):
            continue
        (t, rows), (u, tail) = parts
        t = place(overlay(t, u), reverse=(False, True))
        tr = cut(t, 4)
        l = place(tr[1][1], [0, 1, 2, 4, 3, 5])
        final = a.top(0, l, tr[1][2])
        yield 'I/TB', final, retain(flip_y(rows | tail))


def empty_c():
    # C with A. S with direct index zero on C, C entered only
    # by an arriving row, other than switches starting on A.
    for i in (0, 1):
        fixed = next(rows for name, rows, _, _ in a.wa(i) if name == 'S')
        for n, j, rows in a.ua(i):
            if n == 'S':
                continue
            l = xx(2, yy(3, None, x(1-i)), a.ua_tree(i, n, j, (2,)))
            yield 'I/CA', a.top(i, l, a.a_arm(i)), retain(fixed | rows)

    # C with B. The plan in Z is S opposite I, and the other one
    # is the arriving test in U opposite T.
    lead = a.group(lambda v, w: v == '!l' and a.heading(w) == 'r'
                   and a.label(w) == 's')
    for p in prefix_z():
        if p[1] != 'I' or p[0][:2] != ('S', 0):
            continue
        rows = a.group(lambda v, w: a.heading(v) == 'l' and admit_z((v, w), p))
        after = place(build_z(p)[1][2], [1, None, 4, None, 5])
        for plan, old, bits in prefix_u():
            if old or plan[0] != 'T' or form(plan[1]) == 'S':
                continue
            u = a.group(lambda v, w: a.right_x(v)
                        and admit_u(reflected((v, w)), plan, 0, bits))
            t = place(build_u(plan, old, bits), reverse=(True, True))[1][1]
            l = xx(2, yy(3, None, after), place(t, [0, 1, 4, 5, 6]))
            yield 'I/CB', a.top(0, l, a.b_arm(0)), retain(rows | u | lead)

    # C with T. No W needs a direct entry in C.
    for i in (0, 1):
        for o, (tail, d) in a.vertical(i, 1).items():
            if form(o) == 'S':
                continue
            v = a.vertical_tree(i, 1, o, d, None)
            for other, g, tests, h, incoming in a.cu(i):
                if other == 'S':
                    continue
                route = xx(2, None, place(incoming, [0, 1, 2, 3, 3]))
                r = overlay(v, a.open_arrival(a.long_arm(o), route))
                t = a.top(i, xx(2, None, h), r, 'mix')
                yield 'I/CT', t, retain(tail | tests)

# Each loop uses its own table of required hits. No depth search is used.
EXPECTED = {
    'S/plain': (11, 2867), 'S/A': (4, 1116), 'S/B': (7, 2009), 'S/old-one': (7, 1890),
    'I/plain': (60, 33344), 'I/TA': (8, 4886), 'I/TB': (56, 33880),
    'I/CA': (20, 12196), 'I/CB': (12, 7372), 'I/CT': (90, 50394),
}


def arms():
    counts = Counter()
    hits = Counter()
    for gen in (s_cases, no_h, ordinary_t, empty_c):
        for name, t, rows in gen():
            path = free_path(t)
            assert t[0] in (0, 2) and t[1][0] == 3-t[0]
            assert rows and rows <= a.DOMAIN and retain(rows) == rows
            if name.startswith('S/'):
                assert max(path) < 3 and all(not a.right_x(v) for v, _ in rows)
            counts[name] += 1
            hits[name] += verify_rows(t, sorted(rows), 7)
    result = {k: (counts[k], hits[k]) for k in counts}
    print('choices and reductions', result)
    assert result == EXPECTED

    extra = 0
    for i, mode in ((0, 'a'), (1, 'a'), (1, 'mix')):
        extra += verify_rows(a.top(i, None, None, mode), sorted(a.EXTRA), 7)
    bare = {r for r in EXTRA if r[0] == '!' or f.heading(r[0]) == 'l'}
    for i in (0, 1):
        extra += verify_rows(xx(i, y(1-i), None), sorted(bare), 7)
    assert extra == 3*416+2*107
    print('bare and immediate checks', extra)


def ordinary_sets(side):
    # All pairs from both_fresh.verify, before restricting the empty
    # cell. Reflect in both directions so D is on the left.
    parts = [[], []]
    for name, p, _, rows in candidates():
        if name != 'Z':
            continue
        for d in (0, 1):
            if side == 'S' and p[d][:2] != ('S', 0):
                continue
            if side == 'I' and p[d] != 'I':
                continue
            parts[d].append(frozenset(map(reflected, f.oriented(rows, d))))
    assert tuple(map(len, parts)) == ((19, 19) if side == 'S' else (47, 47))
    for l, r in product(*parts):
        yield 'ordinary', 0, l | r


def marked_sets(side):
    if side == 'S':
        for name, rows, t, _ in c.plans():
            yield name, t[0]//2, rows
            yield name, t[0]//2, flip_y(rows)
    else:
        # T_l cannot be A or B, and T_r has a vertical mark so is
        # not C. These are all the compatible orientations of (I6).
        for gen in (a.ta, a.bt, a.ca, a.cb, a.ct):
            for name, parts in gen():
                rows = frozenset().union(*(s for _, s in parts))
                assert len({t[0] for t, _ in parts}) == 1
                yield name, parts[0][0][0]//2, flip_y(rows) if name == 'BT' else rows


def coverage():
    groups = list(s_cases())+list(no_h())+list(ordinary_t())+list(empty_c())
    for side in ('S', 'I'):
        domain = retain(a.DOMAIN)
        if side == 'S':
            domain = frozenset(r for r in domain if not a.right_x(r[0]))
        allowed = [(t[0]//2, rows) for name, t, rows in groups if name[0] == side]
        assert frozenset().union(*(rows for _, rows in allowed)) == domain
        vertical = {(x, z) for x, z in domain if x == '!l'}
        assert vertical and all(f.heading(z) == 'r' for _, z in vertical)

        # Encode whole sets before checking containment. Keep every
        # arriving row. In particular comparisons are simultaneous.
        pos = {r: 1 << j for j, r in enumerate(sorted(domain))}

        def mask(rows):
            return sum(pos[r] for r in rows & domain)

        targets = {i: {mask(s) for j, s in allowed if j <= i} for i in (0, 1)}
        counted = []
        for gen in (ordinary_sets, marked_sets):
            counts = Counter()
            for name, i, rows in gen(side):
                if not vertical.intersection(rows):
                    continue
                choices = mask(rows)
                assert any(choices & t == choices for t in targets[i]), (side, name)
                counts[i] += 1
            counted.append((counts[0], counts[1]))
        print(side, 'classes, ordinary and marked sets by root', len(domain), counted)

        expected = {'S': (347, [(209, 0), (947, 618)]),
                    'I': (753, [(705, 0), (6885, 390)])}
        assert (len(domain), counted) == expected[side]


def gate(t, reverse=False):
    # DD samples use the actual orientation with empty right-right entry.
    i, l, (k, u, v) = place(t, [0, 1, 2, 5, 6, 7, 8])
    assert i in (0, 2, 4) and k in (1, 3, 5) and i//2 != k//2
    if (k//2 > i//2) != reverse:
        s = yy(3, v, xx(4, v, None))
    else:
        s = xx(4, v, yy(3, v, None))
    return i, l, (k, u, s)


def samples():
    # The first two controls fail when the two fresh tests are interchanged.
    yield xx(0, y(1), yy(1, x(1), y(0))), ('!r', 'lr-')
    yield xx(2, yy(0, None, x(1, y(2))), yy(1, None, x(0))), ('l+rr', '!r')
    yield seven(), None
    yield xx(1, yy(0, x(0), y(1)), yy(0, y(1), x(0))), None
    yield xx(1, yy(2, x(2), y(1)), yy(0, y(1), x(0))), None
    yield xx(1, yy(0, y(1), x(0)), yy(2, x(2), y(1))), None


def right(v):
    return f.heading(v) in ('r', '!r', '!lr')


def dd():
    rows = list(cases())
    assert len(rows) == 4177
    total = []
    for t, control in samples():
        source, target, bad = (witness(2, 9, body(u, 9))
                               for u in (t, gate(t), gate(t, True)))
        for ans in (source, target, bad):
            validate(ans, set())

        def hit(ans, row):
            u = argument(row)
            return exact(read(lambda z, h, _: ans(replace(u, {b: z, g: h}), z), 0))

        if control is not None:
            assert hit(source, control) and hit(target, control) and not hit(bad, control)
        kept = 0
        for row in rows:
            if all(right(v) for v in row) or not hit(source, row):
                continue
            assert hit(target, row), (t, row)
            kept += 1
        total.append(kept)
    print('sample DD hits retained, two reversed controls rejected', total)
    assert total == [276, 263, 812, 692, 629, 659]


if __name__ == '__main__':
    coverage()
    arms()
    dd()
