"""A three-request obstruction to the factorial ceiling in §23.3. Python 3.9+.

Print ordinary simply typed terms and check them by beta-eta normalization.
No operational model of restarts is used to decide the equations.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial

from bounded_returns import (G, I, P, arrow, b, fst, g, lam, normal, o, order,
                             snd, validate)
from least_tables import observe
from lists_prepare import check, replace
from uniform import const, prefix

L, R, D, H = fst, snd, const(b), const(g(I))


def pair(m, tag):
    assert len(set(tag)) == len(tag) == m-2
    x, y = sorted(set(range(m))-set(tag))
    return x, y


@lru_cache(None)
def request(m, tag, name):
    x, y = pair(m, tag)

    def body(c):
        def two(u, v):
            return c(*(u if i == x else v if i == y else R for i in range(m)))

        def guard(direction):
            return const(g(lam([o], lambda z: two(direction, const(z)))))

        if name == 'A':
            t = two(guard(L), D)
        elif name == 'B':
            t = two(const(two(R, D)), H)
        else:
            assert name == 'C'
            t = two(const(two(L, guard(R))), D)
        skip = const(c(*([R]*m)))
        for k in reversed(range(m-2)):
            t = c(*(R if j in tag[:k] else const(t) if j == tag[k] else skip
                    for j in range(m)))
        return t

    out = lam([arrow(*([P]*m), o)], body)
    validate(out, {b, g})
    assert order(out.ty) == 4
    return out


def terminal(m, groups):
    """Allocate the blocks in binder order. None denotes a spare leaf."""
    d = 0
    for tag, names in groups:
        assert names in ('', 'A', 'B', 'C', 'AB', 'AC', 'BC', 'ABC')
        d += 1 if names == 'AC' else len(names)
    n = d
    rest = None
    for tag, names in reversed(groups):
        if not names:
            continue
        x, y = pair(m, tag)
        n -= 1 if names == 'AC' else len(names)
        i, j, k = n, n+1, n+2

        def at(r, label, left=None, right=None):
            t = ((r, label), left, right)
            for a in reversed(tag):
                t = ((r, a), None, t)
            return t

        def end(r):
            return ((r, y), None, None)

        if names == 'ABC':
            rest = at(i, x, end(i), at(j, x, end(i), at(k, y, None, rest)))
        elif names == 'AB':
            rest = at(i, x, end(i), at(j, y, None, rest))
        elif names == 'BC':
            rest = at(i, x, at(j, x, end(j), end(j)), at(j, y, None, rest))
        elif names == 'B':
            rest = at(i, y, None, rest)
        else:
            rest = at(i, x, end(i), ((i, y), None, rest))
    assert n == 0
    return d, rest


def emit(t, blocks, leaf):
    if t is None:
        return leaf
    (r, j), left, right = t
    return blocks[r][j](emit(left, blocks, leaf), emit(right, blocks, leaf))


def witness(m, d, t):
    return prefix(m, d, lambda fs, z: emit(t, fs, z))


def source(m, d, t, y):
    """Distinguish the observers of the d written calls before reduction."""
    def body(z, *gs):
        def go(fs):
            if len(fs) == d:
                return emit(t, fs, z)
            v = replace(y, {g: gs[len(fs)], b: z})
            return v(lam([P]*m, lambda *xs: go(fs+(xs,))))
        return go(())

    head, kids = normal(lam([o]+[G]*d, body))[1]
    if head > 0 and kids == ((d+1, ()),):
        return head-1
    return None


def right_orders(t, d):
    seq = [() for _ in range(d)]
    while t is not None:
        (r, j), _, t = t
        if j not in seq[r]:
            seq[r] += (j,)
    return seq


def confirm(m, groups, tagged=False):
    d, tree = terminal(m, groups)
    t = witness(m, d, tree)
    seq = right_orders(tree, d)
    for tag, names in groups:
        x, y = pair(m, tag)
        if names == 'ABC':
            assert sum(w[:m-1] == tag+(x,) for w in seq) >= 2
        for name in names:
            q = request(m, tag, name)
            check(t(q, b), 0, True)
            if tagged:
                r = source(m, d, tree, q)
                assert r is not None
                # C on the BC pair can hit off the common right path.
                if name != 'C' or 'A' in names:
                    assert seq[r][:m-1] == tag+(y if name == 'B' else x,)
    return d


@lru_cache(None)
def full(slots):
    if not slots:
        return (None,)
    trees = []
    for s in slots:
        children = full(tuple(j for j in slots if j != s))
        trees.extend((s, u, v) for u, v in product(children, repeat=2))
    return tuple(trees)


def small():
    qs = tuple(request(2, (), k) for k in 'ABC')
    counts = Counter()
    for tree in full(tuple(product(range(2), repeat=2))):
        t = witness(2, 2, tree)
        hits = ''
        for k, y in zip('ABC', qs):
            result = observe(t(y, b), 0)
            check(t(y, b), 0, result)
            if result:
                hits += k
        counts[hits] += 1
    assert counts == {'B': 344, '': 88, 'AC': 40, 'C': 40, 'AB': 32,
                      'A': 24, 'BC': 8}
    assert sum(counts.values()) == 576
    print('two slots, two blocks, full trees', dict(counts))

    # The second x must keep the first pair's pin. An older restart loses it.
    d, tree = terminal(2, [((), 'ABC')])

    def rename(u, sigma):
        if u is None:
            return None
        (r, j), a, v = u
        return (sigma[r], j), rename(a, sigma), rename(v, sigma)

    for perm in permutations(range(3)):
        s = rename(tree, perm)
        t = witness(2, d, s)
        for k, y in zip('ABC', qs):
            ok = k != 'C' or perm[0] < perm[1]
            check(t(y, b), 0, ok)
            r = source(2, d, s, y)
            assert r == (perm[2 if k == 'B' else 0] if ok else None)
    print('all six binder orders checked')


def lost_pin():
    # A new mismatch on the left branch restarts block j. If j is older,
    # this loses A's pin. C has not yet put a pin in scope and can retry.
    for m in (3, 4):
        tag = tuple(range(m-2))
        x, y = pair(m, tag)
        for i, j in ((0, 1), (1, 0)):
            end = ((i, y), None, None)
            u = ((i, x), ((j, y), None, end), end)
            for s in reversed(tag):
                u = ((i, s), None, u)
            t = witness(m, 2, u)
            for a in 'ABC':
                q = request(m, tag, a)
                ok = a == 'C' or (a == 'A' and i < j)
                check(t(q, b), 0, ok)
                assert source(m, 2, u, q) == (i if ok else None)
    print('tag mismatch under the observer checked in both orders')


def families():
    subsets = ('', 'A', 'B', 'C', 'AB', 'AC', 'BC', 'ABC')
    for m in (2, 3, 4):
        tags = tuple(permutations(range(m), m-2))
        if m <= 3:
            n = 0
            for choices in product(subsets, repeat=len(tags)):
                confirm(m, tuple(zip(tags, choices)), tagged=(m == 2))
                n += 1
            assert n == 2**(3*len(tags))
            print('arity', m, 'sublists checked', n)
        d = confirm(m, [(tag, 'ABC') for tag in tags], tagged=True)
        assert d == 3*factorial(m)//2
        print('arity', m, 'tagged full example with', d, 'blocks')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    small()
    lost_pin()
    families()
