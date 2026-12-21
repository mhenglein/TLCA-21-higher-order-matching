"""Both arms of the last group must accommodate switches (Section 23.3).

Python 3.9+ without -O. These typed examples do not enumerate shorter trees.
The counts for arbitrary answers are proved in the accompanying paper.
"""
import sys

from both_departures import (FIVE, ROW, SEVEN, argument, at_left, b, close, cost,
                             equation_check, exact, g, inputs, iterative, large_source,
                             make, multi, node, normal, order, pair, pruned, source_call,
                             supply, switches, tagged, tags, validate, witness)
from both_seven import body, x, xx, y, yy


CONTROL = ('!r', '*l+lr')


def seven_direct():
    """Only block s apart from the first three is used on the direct left path."""
    i, k, s, a, u, v = 1, 2, 3, 4, 5, 6
    one = y(i, x(k))
    two = x(k, y(i))
    p = xx(0, x(k), y(0))
    direct = yy(0, x(s, y(i)), y(i))
    l = yy(u, xx(v, y(i), x(u, y(a))), x(u))
    r = y(a, yy(v, x(s), x(k)))
    changed = xx(a, l, r)
    return xx(i, yy(k, p, one), yy(k, yy(s, direct, changed), two))


def tail(m, e, end):
    slots = pair(m, e)

    def convert(tree):
        if tree is None:
            return None
        (i, j), l, r = tree
        return (i+end, slots[j]), convert(l), convert(r)

    return convert(body(seven_direct(), 7))


def build(m, n, selected):
    labels = tags(m)
    xs, ys = zip(*(pair(m, w) for w in labels))
    extras = tuple(item for item in switches(n) if item in selected)
    assert len(extras) == len(selected)
    share = min(3, len(extras))
    old, tree, blocks = make(m, n)
    _, _, i, k = blocks
    start = old-7
    end = start+len(extras)-share

    def step(spec, idx, rest):
        a, row = spec
        if row == 9:
            test = node(idx, ys[a], node(k[a], xs[a]), rest)
        else:
            test = node(idx, xs[a], node(i[a], ys[a]), rest)
        return tagged(idx, labels[a], test)

    e = labels[n]
    # Replace the final tree of (V9) starting from its first pretest.
    final = at_left(tail(m, e, end), 0, node(k[n-1], xs[n-1]))
    first, left, right = final
    second, inner, outer = right
    s, direct, changed = inner
    assert (first, second, s) == ((end+1, xs[n]), (end+2, ys[n]), (end+3, ys[n]))

    for j in reversed(range(share)):
        idx = end+7-share+j
        spec = extras[len(extras)-share+j]
        direct = step(spec, idx, direct)
        outer = step(spec, idx, outer)
        changed = tagged(idx, e, changed)
    final = first, left, (second, (s, direct, changed), outer)
    for idx in reversed(range(end, end+7-share)):
        final = tagged(idx, e, final)
    for idx in reversed(range(start, end)):
        final = step(extras[idx-start], idx, final)

    def graft(root):
        head, l, r = root
        if head[0] == start:
            assert head == (start, e[0])
            return final
        return head, l, graft(r)

    tree = graft(tree)
    d = end+7
    assert d == 4**(n+1)+3+max(0, len(selected)-3)
    pruned(tree, m, d)
    return d, tree, blocks


def cases(m, n, selected, d, blocks):
    labels = tags(m)
    _, _, i, k = blocks
    shifts = (1, 1, 1, 4, 4, 4, 2, 3, 5, 2, 3, 2, 1, 2, 2)
    for label, u, idx in inputs(m, n, blocks, selected):
        if label[0] == 'last':
            idx = d-7+shifts[label[1]-1]
        yield label, u, idx
    yield ('probe',), supply(m, labels[n], argument(CONTROL)), d-6
    for a, row in selected:
        later = {labels[v]: ('r-', 'r-') for v in range(a+1, n)}
        later[labels[a]] = FIVE[row-1]
        later[labels[n]] = ('r-', '+lr')
        yield ('side', a, row), multi(m, later), k[a] if row == 9 else i[a]


def core():
    tree = body(seven_direct(), 7)
    ans = witness(2, 7, tree)
    validate(ans, set())
    pruned(tree, 2, 7)
    rows = SEVEN+(CONTROL,)
    for spec in rows:
        result = close(ans, argument(spec))
        assert exact(result) and normal(result) == normal(ROW), spec
    # The unstarred Y cannot pass the older first y of block 0 here.
    other = close(ans, argument(('!r', '+lr')))
    assert not exact(other) and normal(other) != normal(ROW)
    print("two slots, direct arm", len(rows), "literal control rejected")


def run(m, n, expected):
    from both_landmarks import swap
    selected = switches(n)
    d, tree, blocks = build(m, n, selected)
    ans = witness(m, d, tree)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == d
    old, other, _ = make(m, n, selected)
    previous = witness(m, old, other)
    rows = list(cases(m, n, selected, d, blocks))
    assert len(rows) == expected
    print("slots, earlier, calls, requests", m, n, d, expected)
    failed = []
    for label, u, idx in rows:
        validate(u, {b, g})
        assert order(u.ty) == 4
        value = close(ans, u)
        assert exact(value), label
        if m == 3:
            assert iterative(value, limit=4_000_000), label
            assert source_call(m, d, tree, u) == idx, label
        if label[0] in ('side', 'probe'):
            if not exact(close(previous, u)):
                failed.append(label)
    assert failed == [('side', a, row) for a, row in selected]
    print('earlier tree loses each new side request', len(failed))
    if m == 3:
        t = blocks[0]
        a = 2*n-2
        wrong = witness(m, d, swap(tree, t[0, (a, a+2, a+3)], t[0, (a, a+2)]))
        # Ask the new side questions first, including for the earlier-tree control.
        us = [u for _, u, _ in sorted(rows, key=lambda row: row[0][0] != 'side')]
        equation_check(us, ans, wrong, d, extra_controls=(previous,), product_limit=70_000_000)
    print("passed", expected, "with sources" if m == 3 else "head only")


def sample():
    m, n = 4, 3
    selected = switches(n)
    d, tree, blocks = build(m, n, selected)
    assert d == 262 and build(m, n, selected[::-1]) == (d, tree, blocks)
    ans = witness(m, d, tree)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == d
    results = 0
    longest = 0
    for label, u, idx in cases(m, n, selected, d, blocks):
        if label[0] not in ('last', 'last-age', 'side', 'plus', 'probe'):
            continue
        validate(u, {b, g})
        got, count = large_source(m, d, tree, u)
        assert got == idx, (label, got, idx)
        longest = max(longest, count)
        results += 1
    assert results == 29
    print("sample at 262 calls, sources, longest", results, longest)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    sys.setrecursionlimit(max(5500, sys.getrecursionlimit()))
    core()
    run(3, 1, 95)
    run(3, 2, 465)
    run(4, 2, 465)
    sample()
