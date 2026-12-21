"""A shared older second block, Section 23.3. Python 3.9+, without -O.

For a missing vertical mark in a whole arm after transposition,
check both pieces used beside the trees of (D8). The interchange
proof for arbitrary prefixes is mathematical. Include typed
examples of the interchange and of its projection exception.
"""
from collections import Counter
from itertools import product

from both_dd import ORD, H, V, choices, mask, need
from both_fixed import admit_z, build_z, cell_tree, prefix_z
from both_merge import body, overlay, place, reflected, xx, yy
from both_young import HIT, closed, reductions, tests, turn
from bounded_returns import G, lam, normal, o, validate
from prefix_three import witness


def empty_arm(plan):
    _, l, r = place(build_z(plan), (1, 2, 3, 4, 5))
    return yy(1, xx(6, l, None), xx(6, r, None))


def incoming(f):
    n, _ = cell_tree(0, f, False, 0, 2, 3)
    # For a transfer to the right. The actual first X is left.
    return yy(1, xx(6, n, None), None)


def factors():
    count = Counter()
    for plan in prefix_z():
        left = empty_arm(plan)
        t = xx(0, left, None)
        rows = set()
        for d in (0, 1):
            def accepts(a, z):
                other = reflected((z,))[0] if d else z
                return a != '!l' and admit_z((a, other), plan)
            rows.update(tests(mask(accepts), 0, d))
        count['unmarked'] += 1
        count['direct hits'] += reductions(t, rows)
        # Join in local coordinates by turning an incoming piece from the right.
        for f, g in product(range(4), repeat=2):
            q = overlay(turn(incoming(f), 1), turn(incoming(g), 1, 1))
            body(xx(0, overlay(left, q), None), 7)
            count['joins'] += 1
    marked = set(p for _, ps in choices() for p in ps)
    for p in marked:
        # Nothing comes back from the unmarked arm.
        if p.f != int(p.receive == 'R'):
            continue
        for f in range(4):
            m = need(p, ('S', f))
            if m:
                count['marked'] += 1
                count['marked hits'] += reductions(xx(0, p.tree, incoming(f)), tests(m))
    print('parts', dict(count))
    assert count == {'unmarked': 313, 'direct hits': 156142, 'joins': 5008,
                     'marked': 1827, 'marked hits': 503347}


def interchange(t):
    i, left, right = t
    j, a, b = left
    assert j == right[0] and i % 2 == 0 and j % 2 and i > j
    return j, (i, a, right[1]), (i, b, right[2])


def strengthen(row):
    a, z = row
    if a in ('!l', '!r') and z.startswith('*+'):
        return a, '*' + z[2] + z[1:]
    return row


def observations(t, rows):
    term = witness(2, 7, body(t, 7))
    validate(term, set())
    return {r: normal(lam([o, G], lambda b, g: term(closed(r)(b, g), b))) for r in rows}


def controls():
    rows = set()
    for i, j in product(range(2), repeat=2):
        rows.update(tests(ORD | H | (V & mask(lambda a, z: z.startswith('*'))), i, j))
    assert all(strengthen(row) in rows for row in rows)
    example = xx(1, yy(0, xx(0, yy(1, None, None), None), None), yy(0, None, None))
    examples = [example]
    # Interchange three further choices with both directions used.
    for typ in ('CA', 'CT', 'BT'):
        _, (p, q) = next(z for z in choices() if z[0] == typ)
        def swap(t):
            return None if t is None else (t[0] ^ 1, swap(t[1]), swap(t[2]))
        t = swap(xx(0, overlay(p.tree, place(q.tree, reverse=(0, 1))),
                    place(overlay(p.tree, place(q.tree, reverse=(0, 1))), reverse=(1, 0))))
        _, a, b = t
        examples.append((a[0], (t[0], a[1], b[1]), (t[0], a[2], b[2])))
        assert interchange(examples[-1]) == t
    diff = 0
    for t in examples:
        v = observations(t, rows)
        u = observations(interchange(t), rows)
        for row in rows:
            assert (v[row] == HIT) == (u[strengthen(row)] == HIT)
            if row[0] not in ('!l', '!r'):
                assert v[row] == u[row]
            diff += (v[row] == HIT) != (u[row] == HIT)
        if t == example:
            row = '!l', '*+ll'
            assert v[row] != HIT and u[row] == HIT and u[strengthen(row)] != HIT
    assert (len(examples), len(rows), diff) == (4, 1320, 5)
    print('controls', len(examples), 'rows', len(rows), 'unmodified differences', diff)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    controls()
    factors()
