"""Sharp bound on grouped lists. Section 23.3, (G4) and (G7).

Python 3.9+, without -O. Evaluate the four-block tree on every
productive two-slot class. Test the lifted tree with several groups.
This does not use a solver for the necessary conditions.
"""
from collections import Counter

from both_chains import cases, first
from both_fixed import wz, x, y
from both_merge import argument, body, xx, yy
from both_ordered import EARLY
from both_strict import (data, groups, inputs, last_part, pruned, supply,
                         tagged)
from bounded_returns import b, order, validate
from left_landmarks import extension
from lists_prepare import row as wrap
from prefix_equation import cost
from prefix_three import pair, right_orders, witness
from replay import ROW, normal
from support import exact


def tree4():
    i, j, k, h = range(4)
    left = y(i, wz(k))
    other = x(k, y(i))
    return xx(i, left, xx(j, left, yy(k, other, yy(h, other, None))))


def category(row):
    u, v = (s.lstrip('*') for s in row)
    if '!' not in u+v:
        return 'no guard'
    if u == '!':
        return 'first hit'
    if u == '-':
        return 'first miss'
    if u in ('!r', '!lr'):
        return 'first guard right'
    if u == '!l' or first(u) == 'l':
        return 'first left miss' if '-' in u else 'first left'
    assert first(u) == 'r'
    if v == '!':
        return 'second hit'
    if v == '-':
        return 'second miss'
    if v in ('!r', '!lr') or first(v) == 'r':
        return 'second right'
    assert v == '!l' or first(v) == 'l'
    return 'second left miss' if '-' in v else 'second left'


def table():
    ans = witness(2, 4, body(tree4(), 4))
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == 4
    expected = normal(ROW)
    hits = Counter()
    misses = Counter()
    accepted = []
    for row in cases():
        key = category(row)
        predicted = key in ('first hit', 'first left', 'second hit', 'second left')
        trial = wrap(ans(argument(row), b), 0)
        assert (normal(trial) == expected) == exact(trial) == predicted, row
        if predicted:
            hits[key] += 1
            accepted.append(row)
        else:
            misses[key] += 1
    assert hits == {'first hit': 73, 'first left': 721,
                    'second hit': 34, 'second left': 295}
    assert misses == {'no guard': 2469, 'first miss': 16,
                      'first guard right': 146, 'first left miss': 52,
                      'second miss': 6, 'second right': 347,
                      'second left miss': 18}
    assert len(accepted) == len(set(accepted)) == 1123
    assert all(tuple(label.split(',')) in accepted for label in EARLY[:4])
    print('two-slot classes on (G4)', dict(hits), dict(misses))
    return accepted


def plant(m, v, tags, e):
    """Put the tag of the first block before its x. Test the other
    three in order in each of the two branches. The last delay has
    already read the first tag of d.
    """
    n = max(0, len(v)-1)
    start = n+4*len(tags)
    tail = last_part(m, e, start)
    for tag, idx in reversed(list(groups(v, tags))):
        letters = pair(m, tag)

        def copy(node, on_path):
            if node is None:
                return tail if on_path else None
            code, l, r = node
            block, a = divmod(code, 2)
            return (idx[block], letters[a]), copy(l, False), copy(r, on_path)

        def ready(part):
            for i in reversed(idx[1:]):
                part = tagged(i, tag, part)
            return part

        root, left, right = copy(tree4(), True)
        tail = root, ready(left), ready(right)
        if not v or idx[0] != n:
            tail = tagged(idx[0], tag, tail)
    for i in reversed(range(len(v))):
        if i:
            tail = (i-1, extension(m, v[i-1])[-1]), None, tail
        tail = tagged(i, v[i], tail)
    return start+7, tail


def combined(m, delayed, accepted):
    v, tags, e = data(m, delayed)
    d, t = plant(m, v, tags, e)
    pruned(t, m, d)
    ans = witness(m, d, t)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == d
    words = right_orders(t, d)
    for tag, idx in groups(v, tags):
        a, c = pair(m, tag)
        assert [words[i] for i in idx] == [tag+(j,) for j in (a, a, c, c)]
    rows, _ = inputs(m, v, tags, e)
    assert all(exact(wrap(ans(u, b), 0)) for u in rows)
    checks = 0
    for tag in tags:
        penalties = (e,) if tag == tags[-1] else (tags[-1], e)
        for row in accepted:
            u = supply(m, tag, argument(row), penalties)
            assert exact(wrap(ans(u, b), 0)), (m, tag, row)
            checks += 1
    print('slots, calls, original hits, added hits', m, d, len(rows), checks)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    all_rows = table()
    combined(3, False, all_rows)
    sample = (('!', '-'), ('!l', '-'), ('*l!', '-'), ('+lr', 'r!l'),
              ('@ll', '!lr'), ('r!', 'l+rl'), ('r!l', '*@lr'),
              ('rl!', '@ll'), ('r-', '!l'), ('*r-', 'l!r'))
    assert set(sample) <= set(all_rows)
    combined(4, True, sample)
