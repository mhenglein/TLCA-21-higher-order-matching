"""Five blocks before the next group. Section 23.3.

Positive checks and controls, Python 3.9+ without -O. Necessity of all
five indices in arbitrary pruned answers is a mathematical argument.
"""
import sys
from itertools import permutations
from math import factorial

from both_landmarks import before, equation_check, marker, number, swap
from both_merge import argument, body, verify_rows, xx, yy
from both_fixed import x, y
from both_ordered import EARLY, request
from both_seven import ROWS as SEVEN
from both_strict import (data, extension, is_prefix, last_part, pruned, source_call,
                         supply, tagged)
from bounded_returns import P, arrow, b, g, lam, o, order, validate
from crossing import iterative
from lists_prepare import read, replace
from prefix_equation import cost
from prefix_three import R, pair, source, witness
from replay import ROW, normal
from support import exact
from uniform import const


FIVE = tuple(tuple(w.split(',')) for w in (
    '!,- !l,*r- l-,! l+ll,!r l!r,r- '
    '!r,l- r-,! +rr,!l +rr,l!r'
).split())


def five(q=0, i=1, k=2, h=3, j=4):
    return xx(i, yy(q, None, y(i, x(q))),
              yy(k, y(i, x(k)), yy(h, x(k), xx(j, y(i), None))))


def layout(m, delays):
    v, tags, e = data(m, delays)
    n = len(v)-1 if v else 0
    if v:
        a = extension(m, v[-2])
        tags = [a]+[w for w in tags if w != a]
    earlier = tags[:-1] if v else tags[:]
    start = len(v)
    prefix = start+5*len(earlier)
    d = prefix+(3 if v else 0)+7
    assert d == 5*(factorial(m)//2)+2+n-int(bool(v))
    t = last_part(m, e, d-7)
    if v:
        sub = tags[-1]
        l, r = pair(m, sub)
        first = (n, prefix, prefix+1, prefix+2)
        yi, xk = ((n, r), None, None), ((prefix+1, l), None, None)
        for i, a, other in reversed(tuple(zip(first, (l, l, r, r), (yi, yi, xk, xk)))):
            t = (i, a), other, t
            if i != n:
                t = tagged(i, sub, t)
    for count, tag in reversed(list(enumerate(earlier))):
        l, r = pair(m, tag)
        q, i, k, h, j = range(start+5*count, start+5*count+5)
        back = ((n, 0), None, None) if v else None
        xq = (q, l), None, None
        yi = (i, r), None, None
        xk = (k, l), None, None
        left = (q, r), back, ((i, r), xq, xq)
        end = (h, r), xk, ((j, l), yi, t)
        right = (k, r), ((i, r), xk, xk), end
        t = (i, l), left, right
        for f in (j, h, k, i, q):
            t = tagged(f, tag, t)
    for f in reversed(range(len(v))):
        if f:
            t = (f-1, extension(m, v[f-1])[-1]), None, t
        t = tagged(f, v[f], t)
    pruned(t, m, d)
    return d, t, v, earlier, tags[-1], e


def close(ans, test):
    return read(lambda z, f, _: ans(replace(test, {b: z, g: f}), z), 0)


def restricted(m, tag):
    """Row 3 for tag u alpha. Any unexpected step immediately
    after u is fatal. All mismatches before u skip the block.
    """
    l, r = pair(m, tag)
    core = argument(FIVE[2])

    def call(c):
        def visit(w):
            if w == tag:
                return core(lam([P, P], lambda s, t: c(*(
                    s if j == l else t if j == r else R for j in range(m)))))
            if w == tag[:-1]:
                return c(*(R if j in w else const(visit(tag) if j == tag[-1] else b)
                           for j in range(m)))
            if not is_prefix(w, tag):
                return c(*([R]*m))
            return c(*(R if j in w else const(visit(w+(j,))) for j in range(m)))
        return visit(())
    return lam([arrow(*([P]*m), o)], call)


def guard_test(m, v, tag):
    """Send a pair of ordinary left turns to the five-block group
    under the pin of the last delay. If tag=u alpha, install the
    pair at u with alpha already projecting.
    """
    u, end = v[-2:]
    special = extension(m, u)
    assert tag == special or not is_prefix(u, tag)
    target = u if tag == special else tag
    core = argument(('+ll', '+ll'))
    l, r = pair(m, tag)

    def call(c):
        def visit(w):
            if w == target:
                return core(lam([P, P], lambda s, t: c(*(
                    s if j == l else t if j == r else R for j in range(m)))))
            if w == end:
                return g(lam([o], lambda z: c(*(
                    R if j in end else const(z if j == 0 else b) for j in range(m)))))
            if not (is_prefix(w, target) or is_prefix(w, end)):
                return c(*([R]*m))
            return c(*(R if j in w else const(visit(w+(j,))) for j in range(m)))
        return visit(())
    return lam([arrow(*([P]*m), o)], call)


def reusable(m, v):
    return {extension(m, w) for w in v[:-1] if len(w) == m-3}


def check_lengths():
    # Combinatorial checks only. Include two different start lengths at m=6.
    for m in range(4, 8):
        v, tags, e = data(m, True)
        u, last = v[-2:]
        full = reusable(m, v)
        assert len(full) == factorial(m)//6 and full <= set(tags[:-1])
        words = [extension(m, w) for w in v[:-1]]
        assert len(words) == number(m) == len(set(words))
        assert not {e, last}.intersection(words)
        for t, w in enumerate(words):
            assert all(not is_prefix(x, w) for x in v[t+1:])
        assert {w for w in full if is_prefix(u, w)} == {extension(m, u)}
        with_tests = 5*(factorial(m)//2)+1+len(words)
        print('slots, delays, reusable tags, Q10, Q11', m, len(words), len(full),
              with_tests-len(full), with_tests)


def inputs(m, d, v, earlier, last, e, extra):
    n = len(v)-1 if v else 0
    for f, w in enumerate(v):
        stop = None if f == n else 'cut' if f+1 == n else v[f+2]
        yield marker(m, w, v[f-1] if f else (), stop), f
        yield before(m, w, v[1] if f == 0 else extension(m, v[f-1])), f
    for count, tag in enumerate(earlier):
        penalties = (e,) if tag == last else (last, e)
        q = len(v)+5*count
        for row, shift in zip(FIVE, (1, 1, 0, 0, 1, 1, 2, 2, 2)):
            yield supply(m, tag, argument(row), penalties), q+shift
    if v:
        for name, f in zip(EARLY, (n, n, d-9, d-9)):
            yield supply(m, last, request(2, (), name), (e,)), f
    for row, f in zip(SEVEN, (1, 1, 1, 4, 4, 4, 2, 3, 5, 2, 3, 2, 1, 2, 2)):
        yield supply(m, e, argument(row)), d-7+f
    if v and extra:
        u = v[-2]
        sp = extension(m, u)
        yield restricted(m, sp), len(v)
        for tag in earlier:
            if tag in reusable(m, v):
                yield guard_test(m, v, tag), n


def check(m, delays, extra=False, product=False):
    d, t, v, earlier, last, e = layout(m, delays)
    rows, wanted = zip(*inputs(m, d, v, earlier, last, e, extra))
    ans = witness(m, d, t)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == d
    for j, (row, want) in enumerate(zip(rows, wanted)):
        validate(row, {b, g})
        assert order(row.ty) == 4
        value = close(ans, row)
        assert exact(value) and iterative(value, limit=2_000_000), (m, j)
        actual = source_call(m, d, t, row)
        assert actual == want, (m, j, actual, want)
        if m == 3:
            assert normal(value) == normal(ROW) and source(m, d, t, row) == actual
    print('slots, delays, extra tests, rows, calls', m, delays, extra, len(rows), d)
    if product:
        wrong = witness(m, d, swap(t, d-7, d-6))
        equation_check(rows, ans, wrong, d, product_limit=35_000_000)


def reuse(t, old, target, tag):
    """Reuse a completed delay block for q. Its prefix is already present."""
    if t is None:
        return None
    (i, a), l, r = t
    if i == old and a in tag:
        assert l is None
        return reuse(r, old, target, tag)
    j = target if i == old else i-int(i > old)
    return (j, a), reuse(l, old, target, tag), reuse(r, old, target, tag)


def sharing():
    m = 4
    d, t, v, earlier, last, e = layout(m, True)
    n = len(v)-1
    merge = [(len(v)+5*j, r, tag) for j, tag in enumerate(earlier)
             for r in range(n) if extension(m, v[r]) == tag]
    assert len(merge) == n
    for q, r, tag in sorted(merge, reverse=True):
        t = reuse(t, q, r, tag)
    pruned(t, m, d-n)
    result = witness(m, d-n, t)
    target = list(inputs(m, d, v, earlier, last, e, True))
    bad = [i for i, (test, _) in enumerate(target) if not exact(close(result, test))]
    print('reuse, calls, rows, miss indices', d-n, len(target), bad)
    assert bad == list(range(len(target)-n, len(target)))


def permutations_check():
    assert verify_rows(five(), FIVE, 5) == 9
    good = []
    for p in permutations(range(5)):
        ans = witness(2, 5, body(five(*p), 5))
        if all(exact(close(ans, argument(row))) for row in FIVE):
            good.append(p)
    assert good == [(0, 1, 2, 3, 4), (0, 1, 2, 4, 3), (0, 1, 3, 4, 2)]
    print('orders of this tree only', good)


if __name__ == '__main__':
    # The four-slot equation has more than 600 lambda binders.
    sys.setrecursionlimit(max(2700, sys.getrecursionlimit()))
    permutations_check()
    check_lengths()
    check(3, False, product=True)
    check(4, False)
    check(4, True, extra=True, product=True)
    sharing()
