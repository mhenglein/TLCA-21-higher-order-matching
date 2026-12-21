"""Deleting mismatches and varying the last list. Section 23.3 (DEL, GE).

Python 3.9+, without -O. A singleton, all fifteen one-row deletions
of (B7), and the original full group. Check hits with two evaluators.
"""
from both_grouped import plant
from both_merge import argument
from both_seven import DROP, ROWS, parse, seven
from both_strict import data, inputs, pruned, supply, tagged
from bounded_returns import b, order, validate
from lists_prepare import row as wrap
from prefix_equation import cost
from prefix_three import pair, witness
from replay import ROW, normal
from support import exact


def lift(tree, count, m, tag, start):
    names = pair(m, tag)

    def visit(t):
        if t is None:
            return None
        a, l, r = t
        return (start+a//2, names[a % 2]), visit(l), visit(r)

    out = visit(tree)
    for i in reversed(range(start, start+count)):
        out = tagged(i, tag, out)
    return out


def attach(t, start, tail):
    """Replace the old last group at the exit on the rightmost path."""
    a, left, right = t
    if a[0] >= start:
        return tail
    return a, left, attach(right, start, tail)


def delete(t, start):
    if t is None:
        return None
    (i, j), l, r = t
    if i < start:
        return delete(r, start)
    return (i-start, j), delete(l, start), delete(r, start)


def checked(m, count, t, rows):
    pruned(t, m, count)
    ans = witness(m, count, t)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == count
    for u in rows:
        a = wrap(ans(u, b), 0)
        assert exact(a)
        if m == 3:
            assert normal(a) == normal(ROW)
    return len(rows)


def final_groups(m):
    yield 1, (0, None, None), (('!', '-'),)
    if m == 3:
        for i, code in enumerate(DROP):
            yield 6, parse(code), ROWS[:i]+ROWS[i+1:]
        yield 7, seven(), ROWS


def examples(m):
    v, tags, e = data(m, m == 4)
    d, full = plant(m, v, tags, e)
    start = d-7
    rows, _ = inputs(m, v, tags, e)
    earlier = rows[:-len(ROWS)]
    tests = []
    for r, tree, last in final_groups(m):
        end = lift(tree, r, m, e, start)
        t = attach(full, start, end)
        stripped = delete(t, start)
        assert stripped == lift(tree, r, m, e, 0)
        final = [supply(m, e, argument(row)) for row in last]
        a = checked(m, start+r, t, earlier+final)
        z = checked(m, r, stripped, final)
        tests.append((start+r, a, z))
    if m == 3:
        assert tests == [(9, 9, 1)]+[(14, 22, 14)]*15+[(15, 23, 15)]
    else:
        assert tests == [(49, 55, 1)]
    print('slots, cases, full hits, hits after deletion', m, len(tests),
          sum(a for _, a, _ in tests), sum(z for _, _, z in tests))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    examples(3)
    examples(4)
