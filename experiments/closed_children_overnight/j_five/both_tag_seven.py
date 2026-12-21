"""A nonempty tag on (B7). Section 23.3, equation (T6).

Python 3.9+, no -O. Construct and normalize source terms, with no
interpreter for histories or for skipped blocks. The lower bound
and the reduction to the one-letter tag are arguments in the text.
"""
from functools import lru_cache
from itertools import permutations

from both_merge import argument
from both_seven import ROWS
from bounded_returns import G, I, P, arrow, b, g, lam, normal, o, order, snd, validate
from lists_prepare import replace
from prefix_equation import cost
from prefix_three import pair, witness
from uniform import const


def result(term):
    return normal(lam([o, G], lambda z, f: replace(term, {b: z, g: f})))


HIT = result(g(I))


@lru_cache(128)
def supply(m, tag, row):
    """On a mismatch skip. On completion run the given two-slot supply."""
    x, y = pair(m, tag)
    use = argument(row)

    def call(c):
        def again(a, v):
            return c(*(a if j == x else v if j == y else snd for j in range(m)))

        t = use(lam([P, P], again))
        skip = const(c(*([snd]*m)))
        for k in reversed(range(len(tag))):
            t = c(*(snd if j in tag[:k] else const(t) if j == tag[k] else skip
                    for j in range(m)))
        return t

    term = lam([arrow(*([P]*m), o)], call)
    validate(term, {b, g})
    assert order(term.ty) == 4
    return term


def tagged(i, tag, t):
    for letter in reversed(tag):
        t = (i, letter), None, t
    return t


def build(m, tag, early=False):
    x, y = pair(m, tag)

    def left(i, l=None, r=None):
        return (i, x), l, r

    def right(i, l=None, r=None):
        return (i, y), l, r

    def both_x(i, child):
        return left(i, child, child)

    def both_y(i, child):
        return right(i, child, child)

    h, i, k, u, a, s = range(6)

    def activate(t):
        return t if early else tagged(u, tag, t)

    p = left(h, left(k), right(h))
    direct = both_y(i, left(k))
    back = both_x(k, right(i))
    v = right(u, right(h, both_x(u, right(i)), right(i)),
              left(a, both_x(s, right(a)), both_y(a, left(u))))
    w = left(a, activate(left(u, right(i), left(s))),
             left(u, None, both_y(a, left(k))))
    t = left(i, right(k, p, direct), right(k, right(s, activate(v), w), back))
    for r in reversed(range(6)):
        if r != u or early:
            t = tagged(r, tag, t)
    return t


def check_tree(t, m, used=frozenset()):
    if t is None:
        return
    slot, l, r = t
    assert 0 <= slot[0] < 6 and 0 <= slot[1] < m
    assert slot not in used
    for v in (l, r):
        check_tree(v, m, used | {slot})


def misses(m, tag, early):
    t = build(m, tag, early)
    check_tree(t, m)
    ans = witness(m, 6, t)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == 6
    return [j for j, row in enumerate(ROWS, 1)
            if result(ans(supply(m, tag, row), b)) != HIT]


def verify():
    assert len(ROWS) == 15
    actual = 0
    for m in range(3, 7):
        tags = (list(permutations(range(m), m-2)) if m <= 4 else
                [tuple(range(m-2)), tuple(range(m-1, 1, -1))])
        for tag in tags:
            assert misses(m, tag, False) == []
            assert misses(m, tag, True) == [6, 9]
        print('slots, tags, typed hits, control misses', m, len(tags), 15*len(tags), 2*len(tags))
        actual += len(tags)
    assert actual == 19
    assert misses(2, (), False) == [6, 9]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    verify()
