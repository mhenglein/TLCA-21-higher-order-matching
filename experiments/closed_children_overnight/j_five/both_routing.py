"""One, two or three positions on the rightmost path. Section 23.3.

Python 3.9+, without -O. Verify the removal of one direct arm in
the case Z trees of (F5). Also test the use of the last seven
blocks in the side branches of earlier groups. No negative search.
"""
from both_chains import first
from both_fixed import ROWS, admit_z, build_z, form, prefix_z
from both_merge import argument, body, place, reflected, yy
from both_seven import ROWS as SEVEN
from both_strict import (before, data, extension, last_part, marker, pruned,
                         supply, tagged)
from bounded_returns import b, order, validate
from lists_prepare import row as wrap
from prefix_equation import cost
from prefix_three import pair, right_orders, witness
from replay import ROW, normal
from support import exact


def z_plans():
    # In the reflected table X starts left, and only the right arm
    # of the other reading has direct rows. The left arm can receive
    # arrivals from a change. The direct index does not affect them.
    for p in prefix_z():
        if form(p[0]) != 'S' or p[0][1] != 0:
            continue
        tree = place(build_z(p), reverse=(True, True))
        head, left, right = tree
        assert head == 1 and right[0] == 3
        t = yy(0, left, yy(1, right[1], None))
        keep = {reflected(r) for r in ROWS
                if ROWS[r][1] in ('!', '!r') or ROWS[r][2] == 'r'
                if admit_z(r, p)}
        assert ('r-', '!') in keep
        yield p, t, sorted(keep)


def check_plans():
    hits = 0
    count = 0
    seen = set()
    for _, t, rows in z_plans():
        count += 1
        tree = body(t, 5)
        pruned(tree, 2, 5)
        ans = witness(2, 5, tree)
        validate(ans, set())
        assert order(ans.ty) == 5 and cost(ans) == 5
        for row in rows:
            x, z = (s.lstrip('*') for s in row)
            assert first(x) == 'r'
            assert first(z) == 'l' or z in ('!', '!l')
            trial = wrap(ans(argument(row), b), 0)
            assert exact(trial) and normal(trial) == normal(ROW), row
            seen.add(row)
            hits += 1
    assert (count, len(seen), hits) == (19, 347, 5433)
    print('plans, distinct classes, typed hits', count, len(seen), hits)


TWO = (('l!', '-'), ('r-', 'l!'))
THREE = (TWO[0], ('r-', '!l'), ('r-', 'l!r'))
FOUR = (('!l', '-'), ('l!r', '-'), ('r-', '!l'), ('r-', 'l!r'))


def combined(m, costs, delayed):
    """Use the same last seven binder indices for all side trees."""
    v, tags, e = data(m, delayed)
    assert len(costs) == len(tags)
    n = max(0, len(v)-1)
    first_end = n+sum(costs)
    d = first_end+7
    tail = last_part(m, e, first_end)
    todo = list(range(n, first_end))
    if v:
        todo.insert(sum(costs[:-1]), todo.pop(0))
    assert len(todo) == sum(costs)
    specs = []
    for tag, a in zip(tags, costs):
        idx = todo[:a]
        del todo[:a]
        specs.append((tag, idx))
    checked = []
    _, plan, rlist = next(z_plans())
    assert all(r in rlist for r in THREE[1:])
    for tag, idx in reversed(specs):
        x, y = pair(m, tag)
        i = idx[0]
        if len(idx) <= 2:
            lefts = (TWO[0], ('*l!', '-'), ('l!r', '-'))

            def win(a, z):
                probe = ((first_end, z), None, None)
                return tagged(first_end, tag, ((first_end, a), probe, probe))

            l = win(x, y)
            if len(idx) == 1:
                r, extra = tail, lefts
            else:
                k = idx[1]
                r = tagged(k, tag, ((k, y), win(y, x), tail))
                extra = (*lefts, TWO[1], ('*r-', 'l!'), ('r-', 'l!r'))
        elif len(idx) == 3:
            k, h = idx[1:]

            def convert(node):
                if node is None:
                    return None
                code, a, z = node
                pos, slot = divmod(code, 2)
                block = (k, h)[pos] if pos < 2 else first_end+pos-2
                return (block, (x, y)[slot]), convert(a), convert(z)

            def more(t):
                for block in reversed(range(first_end, first_end+3)):
                    t = tagged(block, tag, t)
                return t

            root, left, right = convert(plan)
            assert root == (k, y) and right[0] == (h, y) and right[2] is None
            r = root, more(left), ((h, y), more(right[1]), tail)
            r = tagged(k, tag, tagged(h, tag, r))
            mate = (first_end, y), None, None
            l = tagged(first_end, tag, ((first_end, x), mate, mate))
            extra = (*THREE, ('*r-', '!l'), ('*r-', 'l!r'), ('*l!r', '-'))
        else:
            assert len(idx) == 4
            j, k, h = idx[1:]
            l = (i, y), None, None
            mate = (k, x), None, None
            r = (k, y), mate, tagged(h, tag, ((h, y), mate, tail))
            r = tagged(j, tag, ((j, x), l, tagged(k, tag, r)))
            extra = FOUR
        tail = (i, x), l, r
        if not v or i != n:
            tail = tagged(i, tag, tail)
        penalties = (e,) if tag == tags[-1] else (tags[-1], e)
        checked.extend(supply(m, tag, argument(row), penalties) for row in extra)
    for i in reversed(range(len(v))):
        if i:
            tail = (i-1, extension(m, v[i-1])[-1]), None, tail
        tail = tagged(i, v[i], tail)
    for i, w in enumerate(v):
        stop = None if i+1 == len(v) else 'cut' if i+2 == len(v) else v[i+2]
        checked.append(marker(m, w, v[i-1] if i else (), stop))
        checked.append(before(m, w, extension(m, v[i-1]) if i else v[1]))
    checked.extend(supply(m, e, argument(row)) for row in SEVEN)
    pruned(tail, m, d)
    paths = right_orders(tail, d)
    for tag, idx in specs:
        x, y = pair(m, tag)
        seq = {1: (x,), 2: (x, y), 3: (x, y, y), 4: (x, x, y, y)}[len(idx)]
        assert [paths[z] for z in idx] == [tag+(j,) for j in seq]
    ans = witness(m, d, tail)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == d
    assert len(checked) == 15+2*len(v)+sum({1: 3, 2: 6, 3: 6, 4: 4}[q] for q in costs)
    for j, u in enumerate(checked):
        trial = wrap(ans(u, b), 0)
        assert exact(trial), (costs, j)
        if m == 3:
            assert normal(trial) == normal(ROW)
    print('slots, calls, hits including extras', m, d, len(checked))


def order_control():
    """Each block uses its tag and then one omitted letter."""
    from itertools import permutations
    v, tags, e = data(3, False)
    assert not v
    a, d = tags
    u = argument(('!', '-'))
    expected = normal(ROW)
    hits = [0, 0]
    for seq in permutations((a, d, e)):
        t = None
        for i, tag in reversed(list(enumerate(seq))):
            t = tagged(i, tag, ((i, pair(3, tag)[0]), None, t))
        pruned(t, 3, 3)
        ans = witness(3, 3, t)
        validate(ans, set())
        assert cost(ans) == 3
        for mode in (0, 1):
            for tag, penalties in ((a, (d, e)), (d, (e,)), (e, ())):
                rule = penalties if mode else ()
                prediction = all(seq.index(tag) < seq.index(z) for z in rule)
                term = wrap(ans(supply(3, tag, u, rule), b), 0)
                assert (normal(term) == expected) == exact(term) == prediction
                hits[mode] += prediction
    assert hits == [18, 11]
    print('order control, hits without and with penalties', hits)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    order_control()
    check_plans()
    combined(3, [1, 1], False)
    combined(3, [2, 2], False)
    combined(3, [2, 3], False)
    combined(3, [3, 3], False)
    combined(4, [1]*11, True)
    for a in range(3):
        combined(4, [2+(j+a) % 3 for j in range(11)], True)
