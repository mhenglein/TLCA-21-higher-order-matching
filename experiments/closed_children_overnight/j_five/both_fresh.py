"""Section 23.3. The first fresh test of the other argument.

Check the six-block factors on typed requests. The argument that
an arbitrary witness supplies suitable factors is in the paper.
Python 3.9+, without -O.
"""
from collections import Counter

from both_chains import DIRS, GUARDS, cases, first
from both_directions import kind
from both_fixed import candidates, form, maximal, wx, wz, y
from both_merge import (body, left, overlay, place, reflected, verify_rows,
                        xx, yy)


def exchange(t):
    if t is None:
        return None
    a, l, r = t
    return a ^ 1, exchange(l), exchange(r)


def orient(t, d):
    return exchange(place(t, reverse=(d, d)))


def oriented(rows, d):
    return frozenset(reflected((z, x)) if d else (z, x) for x, z in rows)


def tag(d, t):
    return yy(1, None, t) if d else yy(1, t, None)


def two_fresh(t, d, immediate=False):
    root, l, r = place(t, [0, 2, 3, 4, 5])
    assert root == 0
    if immediate:
        assert l == y(0, wz(3))
    return xx(0, l if immediate else tag(d, l), tag(d, r))


def one_fresh(t, d):
    root, l, r = t
    assert root == 0 and l[0] == 2
    # l is the S plan. Only a row from the right needs this part.
    # At the second x test it selects the arrival expression.
    incoming = place(l[2], [0, None, 2, None, 3])
    go = xx(4, None, xx(5, None, tag(d, incoming)))
    stay = tag(d, place(r, [0, 2, 3, 4, 5]))
    return xx(0, go, stay)


def heading(x):
    u = x.lstrip('*')
    d = first(u)
    return d if d in DIRS else u


def immediate_rows(two):
    for row in cases():
        x, z = (v.lstrip('*') for v in row)
        if x not in GUARDS and z not in GUARDS:
            continue
        h = heading(x)
        if h == '!' or h == '!l' or (two and h in ('!r', '!lr')):
            yield row
        elif h in DIRS:
            a = kind(x)
            if two:
                if a not in '0d':
                    yield row
            elif h == 'l':
                if a in 'hs' or (a in 'dept' and z == '!'):
                    yield row
            elif z == '!':
                yield row


def verify():
    entries = [v for v in candidates() if v[0] == 'Z']
    keep = maximal()
    left_parts = [left(v, 0)[1] for v in keep]
    total = Counter()
    factors = {name: ([], []) for name in ('DD', 'ID', 'SD')}
    for d in (0, 1):
        for _, plan, t, rows in entries:
            term = orient(t, d)
            group = oriented(rows, d)
            dd = two_fresh(term, d)
            factors['DD'][d].append((dd, group))
            total['DD'] += verify_rows(dd, group)
            if form(plan[d]) == 'I':
                term_id = two_fresh(term, d, True)
                factors['ID'][d].append((term_id, group))
                total['ID'] += verify_rows(term_id, group)
            if form(plan[d]) == 'S' and plan[d][1] == 0:
                ok = frozenset(r for r in group if heading(r[0]) in ('r', '!r'))
                part = one_fresh(term, d)
                factors['SD'][d].append((part, ok))
                total['SD'] += verify_rows(part, ok)
                for v in left_parts:
                    body(overlay(v, part))
                    total['compatible'] += 1
    total['II'] = verify_rows(wx(0, wz(1)), frozenset(immediate_rows(True)), 2)
    # Blanks at the four exits suffice for all additional DD, ID, SD rows.
    total['other ID'] = verify_rows(xx(0, y(0, wz(3)), yy(1, None, None)),
                                    frozenset(immediate_rows(False)))
    y_tests = xx(0, y(1), y(1))
    extra = frozenset(r for r in cases()
                      if r[0] == '!' or (heading(r[0]) in DIRS and r[1] == '!'))
    total['other DD'] = verify_rows(y_tests, extra)
    total['other SD'] = verify_rows(xx(0, None, y(1)), frozenset(
        r for r in extra if heading(r[0]) != 'l'))
    assert total['compatible'] == 7904 and sum(total.values()) - 7904 == 399062
    print('typed hits by case and compatible pairs', dict(total))
    joins = Counter()
    for name, (ls, rs) in factors.items():
        for u, us in ls:
            for v, vs in rs:
                joined = overlay(u, v)
                body(joined)
                joins[name] += 1
                if name == 'SD':
                    for w in left_parts:
                        body(overlay(w, joined))
                        joins['triples'] += 1
        # Additional direct checks on one combined tree of each kind.
        u, us = ls[0]
        v, vs = rs[-1]
        joined = overlay(u, v)
        sample = us | vs
        if name == 'SD':
            joined = overlay(left_parts[0], joined)
            sample |= keep[0][3]
        joins['sample hits'] += verify_rows(joined, sample)
    assert (joins['DD'], joins['ID'], joins['SD']) == (313**2, 47**2, 19**2)
    assert joins['triples'] == 19**2 * 208
    print('direction pairs, triples and direct sample tests', dict(joins))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    verify()
