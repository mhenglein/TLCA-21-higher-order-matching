"""Two lists of subsets in Section 23.3. Python 3.9+, without -O.

Labels a=0,...,n-1 and e=n. Last labels of increasing tuples
determine the tag of each additional block. The order comparisons
are necessary by the proof. Reversals here are negative controls
on the displayed trees only.
"""
from collections import Counter
from itertools import permutations
import sys

from both_five_exit import FIVE, close
from both_landmarks import equation_check, swap
from both_merge import argument
from both_seven import ROWS as SEVEN
from both_strict import last_part, pruned, source_call, supply, tagged
from bounded_returns import P, arrow, b, g, lam, o, order, validate
from crossing import iterative
from prefix_equation import cost
from prefix_three import D, H, L, R, pair, source, witness
from replay import ROW, normal
from support import exact
from uniform import const


def multi(m, active):
    """Use (S) off the list, explicit fields or a two-slot core on it."""
    table = dict(zip("DLRH", (D, L, R, H)))

    def call(c):
        def visit(w):
            if len(w) < m-2:
                return c(*(R if j in w else const(visit(w+(j,))) for j in range(m)))
            x, y = pair(m, w)

            def two(left, right):
                return c(*(left if j == x else right if j == y else R for j in range(m)))

            spec = active.get(w)
            if spec is None:
                return two(const(two(R, D)), const(two(D, R)))
            if isinstance(spec, str):
                return two(*(table[ch] for ch in spec))
            return argument(spec)(lam([P, P], two))
        return visit(())
    return lam([arrow(*([P]*m), o)], call)


def tags(m):
    return list(permutations(range(m), m-2))


def subsets(a, n):
    """Postorder on the increasing lists with minimum a and maximum at most n."""
    def post(path):
        for v in range(path[-1]+1, n+1):
            yield from post(path+(v,))
        yield path
    return post((a,))


def allocate(n):
    t, q, i, k, h, j = {}, {}, {}, {}, {}, {}
    idx = 0
    for a in range(n):
        for r in (0, 1):
            for path in subsets(a, n):
                if len(path) == 1:
                    if not r:
                        q[a] = idx
                        idx += 1
                        i[a] = idx
                    else:
                        k[a] = idx
                t[r, path] = idx
                idx += 1
    for a in range(n):
        if a < n-1:
            h[a] = idx
            idx += 1
        j[a] = idx
        idx += 1
    return idx+7, (t, q, i, k, h, j)


def node(u, a, left=None, right=None):
    return (u, a), left, right


def at_left(tree, depth, extra):
    """Pass the seven tags on the right, then fill one all-left spare."""
    if tree is None:
        assert depth == 0
        return extra
    head, left, right = tree
    if depth:
        return head, left, at_left(right, depth-1, extra)
    return head, at_left(left, 0, extra), right


def seen(path, v):
    return tuple(z for z in path if z < v)+(v,)


def make(m, n):
    labels = tags(m)
    assert 0 < n < len(labels)
    xx, yy = zip(*(pair(m, w) for w in labels))
    d, blocks = allocate(n)
    t, q, i, k, h, j = blocks
    ans = at_left(last_part(m, labels[n], d-7), 7*(m-2), node(k[n-1], xx[n-1]))

    for a in reversed(range(n)):
        x, y = xx[a], yy[a]
        ans = tagged(j[a], labels[a], node(j[a], x, node(i[a], y), ans))
        if a < n-1:
            ans = tagged(h[a], labels[a], node(h[a], y, node(k[a], x), ans))

    for a in reversed(range(n)):
        back = node(k[a-1], xx[a-1]) if a else None

        def side(r, path, v):
            if v <= n:
                u = path+(v,)
                return node(t[r, u], yy[v], side(r, u, v+1), side(r, path, v+1))
            s = path[-1]
            later, earlier = None, None if r else back
            for z in reversed(range(a+1, n+1)):
                if z in path:
                    continue
                idx = t[r, seen(path, z)]
                if z > s:
                    later = node(idx, xx[z], None, later)
                else:
                    earlier = node(idx, xx[z], None, earlier)
            if s == a:
                if r:
                    return node(i[a], yy[a], None, node(k[a], xx[a], later))
                xq = node(q[a], xx[a], later)
                return node(q[a], yy[a], back, node(i[a], yy[a], xq, xq))
            right = (node(i[a], yy[a], None, node(k[a], xx[a], earlier))
                     if r else node(i[a], yy[a], earlier))
            return node(t[r, path], xx[s], later, right)

        for r in (1, 0):
            index = t[r, (a,)]
            root = node(index, yy[a] if r else xx[a], side(r, (a,), a+1), ans)
            ans = tagged(index, labels[a], root)
            if not r:
                ans = tagged(q[a], labels[a], ans)
            for path in reversed(list(subsets(a, n))):
                if len(path) > 1:
                    ans = tagged(t[r, path], labels[path[-1]], ans)
    pruned(ans, m, d)
    return d, ans, blocks


def inputs(m, n, blocks):
    t, q, i, k, _, _ = blocks
    labels = tags(m)
    d = 2**(n+2)+3*n+2

    def test(active):
        assert n in active
        return multi(m, {labels[z]: v for z, v in active.items()})

    for a in range(n):
        later = range(a+1, n+1)
        for row, (core, idx) in enumerate(zip(FIVE, (i, i, q, q, i, i, k, k, k)), 1):
            if a == n-1 and row == 9:
                continue
            rules = {v: "DR" if row in (2, 6, 8) or v == n else "RR" for v in later}
            rules[a] = core
            yield ("ordinary", a, row), test(rules), idx[a]
        if a:
            z = {v: "RR" for v in later}
            z[a-1] = ('r-', '!r')
            z[a] = ('+ll', '+ll')
            yield ("root-age", a), test(z), k[a-1]

        for r in (0, 1):
            first = ('r-', 'l-') if r else "LD"
            for path in subsets(a, n):
                if len(path) == 1:
                    continue
                u = path[-1]
                parent = path[:-1]
                s = parent[-1]
                alpha = {v: "DL" if v in parent else "DR" if v < u else "DD" for v in later}
                alpha[a] = first
                alpha[u] = "DH"
                yield ("witness", r, path), test(alpha), t[r, path]

                root = {v: "DL" if v in path else "DR" for v in later}
                root[a] = ('+rr', '!l') if r else ('!l', '-')
                root[u] = "RL"
                yield ("root", r, path), test(root), t[r, (a,)]
                if r:
                    other = root.copy()
                    other[a] = ('!r', 'l-')
                    yield ("right", r, path), test(other), i[a]

                self_pin = {v: "DL" if v in parent else "DR" for v in later}
                self_pin[a] = first
                self_pin[u] = ('-', '!l')
                yield ("self", r, path), test(self_pin), t[r, path]

                beta = {v: "DL" if v in parent else "RR" for v in later}
                beta[a] = first
                if s == a:
                    beta[s] = ('+rr', 'l+ll') if r else ('l+ll', '*r+rl')
                else:
                    beta[s] = ('-', 'l+ll')
                beta[u] = ('-', '!r')
                yield ("older", r, path), test(beta), t[r, path]

                age = {v: "RL" if v in parent else "RR" for v in later}
                age[a] = ('+rr', '+ll') if r else "LL"
                age[u] = ('-', '+lr')
                if a or r:
                    z = age.copy()
                    if not r:
                        z[a-1] = ('r-', '!r')
                        z[a] = ('+ll', '+ll')
                    else:
                        z[a] = ('!r', 'l-')
                    yield ("younger", r, path), test(z), i[a] if r else k[a-1]
                for p in range(a+1, u):
                    if p in parent:
                        continue
                    z = age.copy()
                    z[p] = ('-', '!r')
                    yield ("separate", r, path, p), test(z), t[r, seen(path, p)]

    yield ("last-age",), test({n-1: ('r-', '!r'), n: ('+ll', '+ll')}), k[n-1]
    shifts = (1, 1, 1, 4, 4, 4, 2, 3, 5, 2, 3, 2, 1, 2, 2)
    for row, (core, shift) in enumerate(zip(SEVEN, shifts), 1):
        yield ("last", row), supply(m, labels[n], argument(core)), d-7+shift


def layout(n):
    d, (t, q, i, k, h, j) = allocate(n)
    assert d == 2**(n+2)+3*n+2
    assert len(t) == 2*(2**(n+1)-2)
    assert sorted(idx for part in (t, q, h, j) for idx in part.values()) == list(range(d-7))
    for a in range(n):
        assert q[a] < i[a] < k[a] < j[a]
        if a:
            assert k[a-1] < q[a]
        if a < n-1:
            assert k[a] < h[a]
        for r in (0, 1):
            assert t[r, (a,)] == (k[a] if r else i[a])
            for path in subsets(a, n):
                if len(path) == 1:
                    continue
                u = path[-1]
                idx = t[r, path]
                assert idx < t[r, path[:-1]] <= k[a]
                assert idx < (q[u] if u < n else k[n-1])
                if r or a:
                    assert (i[a] if r else k[a-1]) < idx
                for p in range(a+1, u):
                    if p not in path:
                        assert t[r, seen(path, p)] < idx
    print("layout only, earlier, calls", n, d)


def run(m, n, count):
    d, tree, blocks = make(m, n)
    assert d == 2**(n+2)+3*n+2
    ans = witness(m, d, tree)
    validate(ans, set())
    assert order(ans.ty) == 5 and cost(ans) == d
    cases = list(inputs(m, n, blocks))
    assert len(cases) == count
    print("slots, earlier, calls, requests", m, n, d, len(cases))
    for label, u, idx in cases:
        validate(u, {b, g})
        assert order(u.ty) == 4
        value = close(ans, u)
        assert exact(value), label
        assert iterative(value, limit=3_000_000), label
        assert source_call(m, d, tree, u) == idx, label
        if m == 3:
            assert normal(value) == normal(ROW) and source(m, d, tree, u) == idx, label
    print("passed", len(cases), "including sources")
    # Reverse the penultimate pivot and its left-side child at tag e.
    t, _, i, _, _, _ = blocks
    other = swap(tree, t[0, (n-1, n)], i[n-1])
    wrong = witness(m, d, other)
    equation_check([u for _, u, _ in cases], ans, wrong, d, product_limit=80_000_000)


def comparisons(m, n, expected):
    d, tree, blocks = make(m, n)
    t, q, i, k, h, j = blocks
    counts = Counter()

    def control(label, u, older, younger):
        assert older < younger
        term = witness(m, d, swap(tree, older, younger))
        value = close(term, u)
        assert not exact(value), (label, older, younger)
        counts[label[0]] += 1

    for label, u, _ in inputs(m, n, blocks):
        if label[0] == 'older':
            _, r, path = label
            control(label, u, t[r, path], t[r, path[:-1]])
        elif label[0] == 'younger':
            _, r, path = label
            a = path[0]
            prev = i[a] if r else k[a-1]
            control(label, u, prev, t[r, path])
        elif label[0] == 'separate':
            _, r, path, p = label
            left = seen(path, p)
            control(label, u, t[r, left], t[r, path])
        elif label[0] == 'root-age':
            a = label[1]
            control(label, u, k[a-1], q[a])
            control(label, u, k[a-1], i[a])
        elif label[0] == 'last-age':
            for j in (d-7, d-6, d-5):
                control(label, u, k[n-1], j)
    assert sum(counts.values()) == expected
    print('order reversals rejected', counts, sum(counts.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    sys.setrecursionlimit(max(5500, sys.getrecursionlimit()))
    for size in (1, 2, 3, 4, 11):
        layout(size)
    for args in ((3, 1, 34), (3, 2, 77), (4, 3, 170), (4, 4, 371)):
        run(*args)
    for args in ((3, 2, 20), (4, 3, 56), (4, 4, 144)):
        comparisons(*args)
