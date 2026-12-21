"""An ordinary right turn at x, leading turns allowed elsewhere (G9).

Small controls of the placement and lifting identities. These are not
the coverage proof. Python 3.9+, without -O.
"""
from both_cross import complete, plans
from both_fixed import maximal
from both_merge import argument, body, place, xx
from both_routing import z_plans
from both_seven import ROWS
from both_strict import (before, data, extension, groups, last_part, marker,
                         pruned, supply, tagged)
from bounded_returns import b, order, validate
from lists_prepare import row as wrap
from prefix_equation import cost
from prefix_three import pair, right_orders, witness
from replay import ROW, normal
from support import exact


def left_samples():
    seen = set()
    for name, _, t, rows in maximal():
        if name == 'Z':
            continue
        key = (name, t[0])
        if key in seen:
            continue
        seen.add(key)
        yield name, t, rows | {('!l', '-')}
    for name, rows, t, _ in plans():
        if name not in seen:
            seen.add(name)
            yield name, t, complete(rows)


def joint(left, right):
    """The first four positions are i,j,k,h or k,i,j,h.
    Start the common side suffix at 4 in either order.
    """
    assert left[0] in (0, 2)
    if left[0] == 0:
        i, j, k, h = 0, 1, 2, 3
        shift = [i, 4, 5, 6, 7, 8]
    else:
        i, j, k, h = 1, 2, 0, 3
        shift = [k, i, 4, 5, 6, 7]
    head, a, b1 = place(left, shift)
    assert head == 2*i
    r = place(right, [k, h, 4, 5, 6])
    assert r[0] == 2*k+1 and r[2][0] == 2*h+1 and r[2][2] is None
    return (i, j, k, h), xx(i, a, xx(j, b1, r))


def check(t, m, d, rows):
    pruned(t, m, d)
    ans = witness(m, d, t)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == d
    for u in rows:
        term = wrap(ans(u, b), 0)
        assert exact(term)
        if m < 4:
            assert normal(term) == normal(ROW)
    return len(rows)


def checks():
    total = old = 0
    left = list(left_samples())
    right = list(z_plans())
    for q, (_, rt, rs) in enumerate(right):
        _, lt, ls = left[q % len(left)]
        (i, j, k, h), t = joint(lt, rt)
        old += int(k < i)
        p = body(t, 11)
        w = right_orders(p, 11)
        assert [w[a] for a in (i, j, k, h)] == [(0,), (0,), (1,), (1,)]
        assert not any(w[4:])
        total += check(p, 2, 11, [argument(x) for x in sorted(ls | set(rs))])
    print('left samples, joint checks, older cases, hits', len(left), len(right), old, total)


def grouped(m, left_cases):
    left = list(left_samples())
    right = list(z_plans())
    v, tags, e = data(m, m == 4)
    assert len(left_cases) == len(tags)
    n = max(0, len(v)-1)
    start = n+4*len(tags)
    d = start+7
    tail = last_part(m, e, start)
    tests = [supply(m, e, argument(row)) for row in ROWS]
    for r, w in enumerate(v):
        stop = None if r+1 == len(v) else 'cut' if r+2 == len(v) else v[r+2]
        tests.append(marker(m, w, v[r-1] if r else (), stop))
        tests.append(before(m, w, extension(m, v[r-1]) if r else v[1]))
    spans = list(zip(groups(v, tags), left_cases))
    for (tag, idx), option in reversed(spans):
        _, lt, ls = left[option]
        _, rt, rs = right[option]
        (i, j, k, h), t = joint(lt, rt)
        x, y = pair(m, tag)
        sites = (*idx, *range(start, d))
        late = bool(v and tag == v[-1])
        if late:
            assert idx[i] == n and i == 0

        def side(tree):
            if tree is None:
                return None
            a, z, w = tree
            return (sites[a//2], (x, y)[a % 2]), side(z), side(w)

        def prepare(ids, node):
            for r in reversed(ids):
                node = tagged(r, tag, node)
            return node

        def arm(node):
            return prepare(sites[4:], side(node))

        a = arm(t[1])
        b1 = arm(t[2][1])
        right_arm = t[2][2]
        c = arm(right_arm[1])
        d1 = arm(right_arm[2][1])
        dest = (sites[h], y), d1, tail
        dest = (sites[k], y), c, dest
        dest = (sites[j], x), b1, dest
        if late:
            a = prepare(idx[1:], a)
            dest = prepare(idx[1:], dest)
        tail = (sites[i], x), a, dest
        if not late:
            tail = prepare(idx, tail)


        penalties = (e,) if tag == tags[-1] else (tags[-1], e)
        choices = [next(row for row in sorted(ls) if rule(*row)) for rule in (
            lambda x, z: x == '!l',
            lambda x, z: x.startswith('@'),
            lambda x, z: x == 'l!r' and z.startswith('*'),
            lambda x, z: z == '!l')]
        choices.extend(rs[::35])
        choices.append(('!', '-'))
        tests.extend(supply(m, tag, argument(row), penalties) for row in choices)
    for r in reversed(range(len(v))):
        if r:
            tail = (r-1, extension(m, v[r-1])[-1]), None, tail
        tail = tagged(r, v[r], tail)
    total = check(tail, m, d, tests)
    print('slots, calls, lifted hits', m, d, total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    checks()
    grouped(3, [13, 14])
    grouped(3, [1, 2])
    grouped(4, [2, 13, 14, 1, 2, 13, 14, 1, 2, 13, 1])
