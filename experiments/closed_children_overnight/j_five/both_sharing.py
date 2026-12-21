"""An older unused-on-exit block or four distinguished blocks, Section 23.3.

This is the exceptional later C facing A in (L6). Coordinates are
reflected in x only. Positive reductions, Python 3.9+, without -O.
"""
from collections import Counter

from both_dd import EXTRA
from both_distinct import assembly, fill_old, gate, index, plain, plans
from both_fixed import wz, x, y
from both_merge import body, place, xx, yy
from both_old import AA, choices, direct, later, neighbor
from both_young import HIT, closed, tests, turn
from bounded_returns import G, lam, normal, o, order, validate
from prefix_equation import cost
from prefix_three import witness


def shift(t):
    return place(t, [0, 1, 2, 4, 5, 6, 7])


def changed(t):
    root, (first, l, w), r = t
    assert (root, first, w[0]) == (4, 1, 11)
    assert w[1] == y(2, x(0))
    # New index 3 after the first three. The exit takes x-left,
    # y-right, x-left and y-right. It uses precisely 2, 0, 3, 1.
    v = xx(3, yy(1, w[1], None), shift(w))
    return root, (first, shift(l), v), shift(r)


def choices_and_tests():
    for start in plans():
        if index(start) != 3:
            continue
        for q, early, meet in later(start):
            if not meet:
                continue
            for name, a, b in plain():
                if name != 'AT' or b.bits[0][:2] != ('S', 0):
                    continue
                for bits in choices(early):
                    # These are the trees and the three nonempty cells of
                    # both_old.later_c. The fourth has no starting rows.
                    first = direct(a, 0, 1)[1]
                    last = turn(direct(b, 0), dz=1)[2]
                    l = yy(0, first, last)
                    r = yy(1, q.tree[1], neighbor(bits, wz(4)))
                    rows = (tests(fill_old(a, q)) | tests(q.rows, 1)
                            | tests(fill_old(AA, b) & gate(bits), 1, 1))
                    yield (start.name, early), changed(assembly(2, l, r)), rows


def check(t, rows):
    ans = witness(2, 8, body(t, 8))
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == 8
    for row in sorted(rows):
        v = lam([o, G], lambda z, h: ans(closed(row)(z, h), z))
        assert normal(v) == HIT, (t, row)
    return len(rows)


def run():
    counts = Counter()
    total = 0
    for name, t, rows in choices_and_tests():
        counts[name] += 1
        assert t[1][2][1][2] is None
        total += check(t, rows)
    print('later C, choices and reductions', counts, total)
    assert sum(counts.values()) == 144 and total == 98464
    assert check(xx(2, y(0), y(1)), EXTRA) == 141
    print('bare rows before filling', len(EXTRA))


if __name__ == '__main__':
    run()
