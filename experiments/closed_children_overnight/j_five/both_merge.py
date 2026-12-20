"""Section 23.3. Combining two arms at six blocks. Python 3.9+.

Only positive certificates. Verify all factors by reduction of typed
terms with b in the other factor's holes. The common tree replaces
such b leaves. Test every pair for compatibility of the replacements.
"""
from collections import Counter
from functools import lru_cache

from both_chains import cases, request
from both_five import tree
from both_fixed import branch, maximal, wx, wz, x, y
from bounded_returns import b, order, validate
from lists_prepare import check
from prefix_equation import cost
from prefix_three import witness


def xx(i, l, r):
    return 2*i, l, r


def yy(i, l, r):
    return 2*i+1, l, r


def indices(t):
    if t is None:
        return set()
    a, l, r = t
    return {a//2} | indices(l) | indices(r)


def place(t, positions=range(6), reverse=(False, False)):
    if t is None:
        return None
    a, l, r = t
    i, side = divmod(a, 2)
    if reverse[side]:
        l, r = r, l
    return (2*positions[i]+side, place(l, positions, reverse),
            place(r, positions, reverse))


def change(t, before, after):
    if t == before:
        return after
    if t is None:
        return None
    a, l, r = t
    return a, change(l, before, after), change(r, before, after)


def overlay(t, s):
    """Extend both by replacing some b leaves. Fail on unequal heads."""
    if t is None or s is None:
        return t or s
    a, l, r = t
    d, u, v = s
    assert a == d
    return a, overlay(l, u), overlay(r, v)


def short_z(plan):
    """The extra four-block trees, written with the chosen arm right."""
    a, o = plan
    if a[0] == 'S' and o[0] == 'R':
        assert a[1] == 4 and o[1] == 3
        left = xx(1, yy(2, x(2, y(1)), yy(3, x(2, y(1)), x(0))), y(1))
        right = xx(1, y(1, x(0)), yy(2, wx(3, x(2)), x(2, y(1))))
        return yy(0, left, right)
    left = {'I': x(0, wx(1)), 'J': xx(1, y(1, x(0)), x(0, y(1))),
            'K': wx(1, x(0))}[a]
    _, j, f = o
    assert j == 7
    if f in (0, 3):
        end = (y(2, yy(3, x(0), x(1))) if f == 3
               else yy(3, x(0, x(1)), y(2, x(1))))
        right = yy(1, xx(2, end, wz(3, y(2))), x(1, x(0, wx(2))))
    else:
        end = wx(1, x(0)) if f == 1 else xx(1, y(1, x(0)), x(0, y(1)))
        right = xx(2, yy(3, end, yy(1, y(2, x(1)), x(1, y(2)))),
                   yy(1, wz(3, y(2)), y(2)))
    return yy(0, left, right)


def direct(o):
    return isinstance(o, tuple) and o[1] in (3, 7)


def recipe(item):
    """Give the four-block tree or the arm needing the last X block."""
    name, opt, t, _ = item
    used = sorted(indices(t))
    if len(used) <= 4:
        return 'pack', place(t, {q: j for j, q in enumerate(used)})
    parts = opt[0] if name == 'U' else opt
    if not any(map(direct, parts)):
        return 'identify', place(t, [0, 1, 2, 3, 3])
    if all(o[0] == 'R' for o in parts):
        _, l, r = place(t, [0, 1, 0, 2, 3])
        # Both arms start with x_1. After its change test y_0
        # again. This repeats the outer decision, so prune it.
        return 'reuse', yy(0, (l[0], l[1], l[2][1]), (r[0], r[1], r[2][2]))
    d, = (i for i, o in enumerate(parts) if direct(o))
    o = parts[d]
    if o[1] == 7 or parts[1-d][0] == 'S':
        assert name == 'Z'
        return 'extra', place(short_z((parts[1-d], o)), reverse=(False, not d))
    return 'split', d


def left(item, i):
    # x_i first and x_4 as the next test on the left. The other
    # half may change x_i to left and return through this same test.
    name, opt, t, _ = item
    mode, arg = recipe(item)
    if mode != 'split':
        return 0, xx(i, xx(4, place(arg, [1-i, 2, 3, 5]), None), None)
    d = arg
    # The arrival subtree can use block 3 instead of 4.
    if name == 'U':
        t = change(t, wx(4, x(1)), wx(3, x(1)))
    else:
        t = change(t, wz(4, y(1)), wz(3, y(1)))
    uses_s = name == 'Z' and opt[d][0] == 'S'
    pos = [1-i, 5, 2, 3, 4] if uses_s else [1-i, 2, 5, 3, 4]
    end = y(4, x(3))
    base = change(place(t, pos), x(4, end), end)
    tag = 1-d
    tail = xx(5, branch(3, tag, end, None), None)
    return tag, xx(i, xx(4, base, tail), None)


def right(item, tag):
    name, opt, _, _ = item
    assert name in ('P', 'U')
    mode, arg = recipe(item)
    flip = (True, True)
    end = None
    if mode == 'split':
        d = 1-arg  # reflected arm
        # Record the opposite tag, on h or on z.
        h, z = (2, 3) if d == tag else (3, 2)
        t = place(item[2], [0, 1, h, z, 5], flip)
        t = change(t, wx(5, x(1)), wx(z, x(1)))
        end = y(5, x(z))
        t = change(t, x(5, end), end)
    else:
        t = place(arg, reverse=flip)
    root, go, stay = t
    assert root in (0, 2) and stay[0] == root+1
    tail = xx(5, branch(3, tag, None, end), go)
    return root//2, (root, xx(4, None, tail), stay)


def body(t, depth=6):
    codes = {}

    def visit(v, p):
        if v is not None:
            a, l, r = v
            codes[p] = a
            visit(l, 2*p)
            visit(r, 2*p+1)
    visit(t, 1)
    return tree(codes, depth)


def reflected(row):
    return tuple(w.translate(str.maketrans('lr', 'rl')).replace('!rl', '!lr')
                 for w in row)


@lru_cache(None)
def argument(row):
    return request(*row)


def verify_rows(t, rows, depth=6):
    term = witness(2, depth, body(t, depth))
    validate(term, set())
    assert order(term.ty) == 5 and cost(term) == depth
    for row in rows:
        try:
            check(term(argument(row), b), 0, True)
        except AssertionError as exc:
            raise AssertionError((row, t)) from exc
    return len(rows)


def verify():
    first = maximal()
    second = [r for r in first if r[0] in ('P', 'U')]
    leading = frozenset(r for r in cases() if r[0] in ('!', '!r'))
    print('recipes', dict(Counter(recipe(r)[0] for r in first)))
    assert len(second) == 76 and len(leading) == 146
    tests = Counter()
    table = {}
    for j, item in enumerate(second):
        rows = frozenset(map(reflected, item[3])) | leading
        for tag in (0, 1):
            i, t = right(item, tag)
            tests['right'] += verify_rows(t, rows)
            table[j, tag] = i, t
    for item in first:
        ts = [left(item, i) for i in (0, 1)]
        for tag, t in ts:
            tests['left'] += verify_rows(t, item[3])
        assert ts[0][0] == ts[1][0]
        for j in range(len(second)):
            i, t = table[j, ts[0][0]]
            body(overlay(ts[i][1], t))
            tests['pairs'] += 1
    print('typed hits and compatible pairs', dict(tests))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    verify()
