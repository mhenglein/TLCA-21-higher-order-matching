"""Two slots, Section 23.3. A fresh second slot on just one guarded arm.

Check the positive construction. The selection of plans for trees
of any depth is mathematical. Python 3.9+, without -O.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from both_chains import DIRS, GUARDS, cases
from both_directions import kind
from both_fixed import (ROWS, admit_z, branch, build_z, form, maximal, prefix_z,
                        x, y, wz)
from both_fresh import heading, orient, oriented
from both_merge import (argument, body, change, left, overlay, place, reflected,
                        verify_rows, xx, yy)
from bounded_returns import b
from lists_prepare import check
from prefix_three import witness


def label(word):
    return kind(word) if heading(word) in DIRS else heading(word)


def detail(word):
    a = word.lstrip('*')
    return a[0] if a[0] in '+@' else label(word)


# The D side is left. Handle !lr separately in complete().
DOMAIN = frozenset((a, z) for a, z in cases()
                   if heading(a) in ('l', '!l')
                   and heading(z) in ('l', 'r', '!l', '!r')
                   and (a.lstrip('*') in GUARDS or z.lstrip('*') in GUARDS)
                   and not (a == '!l' and z.startswith('!')))


def group(predicate):
    return frozenset((a, z) for a, z in DOMAIN if predicate(a, z))


def complete(rows):
    return rows | frozenset((a, '!lr') for a, z in rows
                            if z == '!l' and (a, '!r') in rows)


# W is fixed X starting left. The tests on other rows come separately.
W = {p: group(lambda a, z: a == '!l' or admit_z((a, z), p))
     for p in prefix_z()}


# V fixes Z, with ordinary direction d. The direct right-X test is unused.
def vertical(d):
    for p in prefix_z():
        if form(p[1-d]) == 'S' and p[1-d][1] == 0:
            yield (p[d], p[1-d][2]), p


@lru_cache(None)
def fixed(v, d):
    return orient(build_z(dict(vertical(d))[v]), d)


def vertical_groups(d):
    for v, p in vertical(d):
        admitted = oriented({r for r in ROWS if r[1] != '!lr' and admit_z(r, p)}, d)
        yield v, group(lambda a, z: heading(z) != DIRS[d] or (a, z) in admitted)


V = tuple(dict(vertical_groups(d)) for d in range(2))
NO_RIGHT = group(lambda a, z: z != '!r')
NO_X_LEFT = group(lambda a, z: a != '!l' or heading(z) == 'r')
RIGHT = group(lambda a, z: heading(z) == 'r')
OLD = group(lambda a, z: a != '!l' or z.startswith('*'))


def arm(v):
    return form(v[0])


def sink(i, d, f):
    q = fixed(('I', f), d)
    assert q[0] == 0 and q[2][0] == 2
    return place(q[2][1], [i, None, 2, None, 3])


def alternate(f, g):
    if f == g == 0:
        return y(0, wz(2))
    return yy(1, sink(0, 0, f), sink(0, 1, g))


def wrap(i, l, r, rest, extra=None):
    return xx(i, yy(1-i, l, r), xx(4, xx(5, rest, extra), None))


def direct(v, i=0):
    # Right Z arm of V. No incoming X turn needs its separator.
    t = fixed(v, 1)[1]
    if arm(v) == 'S':
        assert t[0] == 2
        return place(t[1], [i, None, 3, 4, 5])
    if arm(v) == 'R':
        assert t[1][0] == 4
        t = change(t, t[1], t[1][1])
        return place(t, [i, 3, None, 4, 5])
    return place(t, [i, 3, 4, 4, 5])


def horizontal(p):
    return place(build_z(p), [1, 2, 3, 4, 5])


def simple_w(names):
    for w, rows in W.items():
        if form(w[0]) in names and form(w[1]) == 'S' and w[1][1] == 0:
            yield w, rows | RIGHT


def allow_a(word, f, g):
    return detail(word) == '+' or (detail(word) == '@' and f == g == 0)


def separate():
    # Only the left Z arm has leading Z. Only the other has leading X.
    for w, rows in simple_w('IJKR'):
        t = horizontal(w)
        for v, vs in V[1].items():
            if arm(v) == 'S':
                continue
            r = yy(2, t[2][1], direct(v))
            yield 'separate', NO_RIGHT & NO_X_LEFT & rows & vs, wrap(
                0, t[1], r, alternate(0, v[1]))


def one():
    # Both leading groups on the left. No leading Z on the right.
    for q, qs in V[0].items():
        if arm(q) == 'S':
            continue
        f = q[1]
        for v, vs in V[1].items():
            g = v[1]
            rows = NO_RIGHT & qs & vs
            if arm(q) == 'I':
                rows &= group(lambda a, z: z != '!l' or allow_a(a, f, g))
                l, incoming = y(0, x(1)), x(1)
                name = 'A'
            else:
                t = fixed(q, 0)[1]
                if arm(q) == 'R':
                    t = t[0], t[1], t[2][1]
                _, l, incoming = place(t, [0, 1, None, 3, 4])
                name = 'B'
            r = yy(2, incoming, direct(v))
            yield name, rows, wrap(0, l, r, alternate(f, g))


def no_a():
    base = group(lambda a, z: a != '!l' or (heading(z) == 'l' and label(z) == 's'))
    for w, rows in W.items():
        if w[0] == 'I' and form(w[1]) not in 'SI':
            yield 'B-other', base & rows, wrap(
                0, x(1, y(0)), horizontal(w)[2], alternate(0, 0))
    rows = W['I', 'I'] & group(lambda a, z: a != '!l' or label(z) in 'spt')
    yield 'B-B', rows, wrap(0, x(1, y(0)), x(1, y(0)), alternate(0, 0))


def one_a():
    for f, g in product(range(4), repeat=2):
        rows = V[1]['I', g] & group(lambda a, z: z != '!r' or allow_a(a, f, g))
        r, rest = y(0, x(1)), alternate(f, g)
        yield 'A-A', rows & V[0]['I', f] & group(
            lambda a, z: z != '!l' or allow_a(a, f, g)), wrap(0, r, r, rest)
        if f < 2:
            yield 'B-A', rows & V[0]['J', f], wrap(0, x(1, y(0)), r, rest)


def from_j(a, z, f):
    if a == '!l':
        return heading(z) == 'r'
    m, n = label(a), label(z)
    if z == '!l':
        return m in 'despt'
    if heading(z) != 'l':
        return True
    if m not in 'cdept':
        return m in 'hs'
    if m == 'c':
        return detail(z) == '+'
    if n not in 'cdept':
        return n in 'hs'
    if n == 'c':
        return detail(a) == '@' and f == 0
    return m != 'd' if f == 0 else n != 'd'


def mixed():
    for g in range(4):
        vs = V[1]['I', g]
        for f in (0, 1):
            rows = vs & group(lambda a, z: from_j(a, z, f) and
                              (z != '!r' or allow_a(a, f, g)))
            yield 'J', g, rows, x(1, y(2)), alternate(f, g)
        for w, rows in simple_w('RK'):
            rows |= group(lambda a, z: z == '!r')
            rows &= vs & NO_X_LEFT & group(lambda a, z: z != '!r' or allow_a(a, 0, g))
            yield form(w[0]), g, rows, horizontal(w)[1][2], alternate(0, g)


def compatible(a, z, name, s, p, t):
    a, z = a.lstrip('*'), z.lstrip('*')
    i = int(a[-1] == 'r')
    if z not in ('!l', 'l!r'):
        return True
    leading = z == '!l'
    if a.startswith('l+l'):
        return s[i] == leading
    if name != 'K':
        return True
    if a.startswith(('l+r', 'lr+r')):
        return p[i] == leading
    if a.startswith('lr+l'):
        return (t[i] == 1) == leading
    if a.startswith('@'):
        return t[i] != 0 or not leading
    return True


def bits():
    for name, g, rows, other, rest in mixed():
        options = product(range(2), repeat=2)
        for s in options:
            for p in product(range(2), repeat=2) if name == 'K' else [(1, 1)]:
                for t in product(range(2 if g else 3), repeat=2) if name == 'K' else [(0, 0)]:
                    ok = frozenset((a, z) for a, z in rows
                                   if compatible(a, z, name, s, p, t))

                    def choose(i):
                        u = x(1) if s[i] else y(0, x(1))
                        v = (yy(4, wz(5), x(1)), x(1), y(0, x(1)))[t[i]]
                        return xx(3, y(3, u), v)

                    h = other
                    if name == 'K':
                        h = yy(2, *(x(1) if v else wz(4) for v in p))
                    l = xx(2, yy(2, choose(0), choose(1)), h)
                    yield name+'-A', ok, wrap(0, l, y(0, x(1)), rest)


def old_one():
    for w, rows in simple_w('RJK'):
        _, l, r = build_z(w)
        if form(w[0]) == 'R':
            l = change(l, l[2], l[2][1])
        go = place(l[2], [0, 1, None, 2, 3])
        stay = place(l[1], [0, 1, None, 2, 3])
        incoming = place(r[1], [0, 2, 3, 4, 5])
        for v, vs in V[1].items():
            other = yy(2, incoming, direct(v, 1))
            rest = yy(0, go, sink(1, 1, v[1]))
            yield 'old-one', NO_RIGHT & OLD & rows & vs, wrap(1, stay, other, rest)


def old_two():
    for w, rows in W.items():
        if any(form(o) == 'S' for o in w):
            continue
        for use in [(0,), (1,), (0, 1)]:
            if any(w[d] == 'I' for d in use):
                continue
            allow = [DIRS[d] for d in use]
            ok = rows & OLD & group(lambda a, z: a != '!l' or heading(z) in allow)
            _, *parts = build_z(w)
            stay = [p[1] if d in use else place(p, [0, 2, 3, 4, 5])
                    for d, p in enumerate(parts)]
            for tag in (0, 1):
                ends = [None, None]
                go = [None, None]
                for d in use:
                    assert parts[d][0] == 2
                    u = parts[d][2]
                    if form(w[d]) == 'R':
                        h, z = (2, 3) if d == tag else (3, 2)
                        u = place(u, [0, 1, h, z, 5])
                        u = change(u, wz(5, y(1)), wz(z, y(1)))
                        if w[d][1] == 3:
                            e = ends[d] = y(5, x(z))
                            u = change(u, x(5, e), e)
                    go[d] = u
                end = yy(0, *ends) if all(ends) else ends[0] or ends[1]
                yield 'old-two', ok, wrap(1, *stay, yy(0, *go), branch(3, tag, None, end)), tag


def plans():
    for constructor in (separate, one, no_a, one_a, bits, old_one):
        for name, rows, t in constructor():
            yield name, rows, t, None
    yield from old_two()


def verify():
    assert len(DOMAIN) == 694 and len(W) == 313 and tuple(map(len, V)) == (19, 19)
    # Reflect M6's left factor so that its ordinary X direction is right.
    partners = {i: [(1-tag, place(u, reverse=(True, True)))
                    for tag, u in (left(p, i) for p in maximal())] for i in (0, 1)}
    counts, checks, pairs = Counter(), Counter(), Counter()
    seen = set()
    double = negative = combined = 0
    keep = maximal()
    for name, rows, t, tag in plans():
        counts[name] += 1
        seen.update(rows)
        full = complete(rows)
        double += len(full) - len(rows)
        checks[name] += verify_rows(t, full)
        if name == 'old-two' and tag == 0:
            # Drop the old selector at the two exceptional exits.
            e = t[2][1][2][2]
            if e is not None and e[0] == 1:
                bad = ('lr+rl', 'l!r')
                assert bad in full
                check(witness(2, 6, body(change(t, e, e[2])))(argument(bad), b), 0, False)
                negative += 1
        if counts[name] == 1:
            # Check one full overlay per family as a control.
            j, u = next((j, u) for j, (s, u) in enumerate(partners[t[0]//2])
                        if tag is None or s == tag)
            extra = frozenset(map(reflected, keep[j][3]))
            combined += verify_rows(overlay(u, t), full | extra)
        for s, u in partners[t[0]//2]:
            if tag is None or s == tag:
                body(overlay(u, t))
                pairs[name] += 1
    assert seen == DOMAIN and double == 5526 and negative == 1
    assert (sum(counts.values()), sum(checks.values()), sum(pairs.values())) == (
        1254, 673067, 227552)
    print('domain, double tests, combined hits, negative control',
          len(seen), double, combined, negative)
    for name in counts:
        print(name, counts[name], checks[name], pairs[name])
    print('trees, typed hits, compatible pairs',
          sum(counts.values()), sum(checks.values()), sum(pairs.values()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    verify()
