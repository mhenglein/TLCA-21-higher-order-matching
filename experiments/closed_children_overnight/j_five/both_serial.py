"""Tests for (R1)–(R5) and (R6)–(R8) of §23.3. Python 3.9+, no extra packages.

Queries and replies use addresses in a one-block probe. Check them by
normalizing typed terms, independently of the combinatorial count. These
are finite controls. In particular a serial cost is not a lower bound
for an interleaved answer.
"""
from itertools import product
from random import Random

from bounded_returns import G, I, P, arrow, b, fst, g, lam, normal, o, order, snd, validate
from both_chains import exposure
from both_five import request
from lists_prepare import check, replace
from uniform import const


def sizes(m):
    """Integer computation of the two bounds. D*_1 is defined separately."""
    last = (1 << m) - 1
    p, c, data = 1, 0, 1
    for i in range(1, last + 1):
        k = i.bit_length() - 1
        p *= m - k
        c += p
        r = (2 << k) - 1 - i or 2 << k
        data *= r ** p
    if m == 1:
        data = 1
    else:
        data, rem = divmod(data, 1 << (2*m))
        assert not rem
    return p, c, data


def histories(m):
    """Rank tuples in the alternating order of (R3), starting ranks at 0."""
    out = []
    level = [()]
    for i in range(1, 1 << m):
        n = m + 1 - i.bit_length()
        level = [v + (s,) for v in level for s in range(n)]
        out.extend(sorted(level, key=lambda x: (x[1:], x[0])))
    assert len(out) == sizes(m)[1]
    assert all(v[0] != w[0] for v, w in zip(out, out[1:]))
    return out


def available(m, tree, v):
    used = {tree[v[:i]] for i in range(len(v))}
    assert len(used) == len(v)
    return sorted(set(range(m)) - used)


def expand(tree, v, s):
    assert v not in tree
    tree = {**tree, v: s}
    holes = sorted({w + x for w in tree for x in '01'} - tree.keys(),
                   key=lambda a: (len(a), a))
    return tree, [w for w in holes if len(w) == len(holes[0])]


def supply(m, reply):
    """Realize the entire row, including discarded arguments and restarts."""
    def body(c):
        def read(tree, v, h):
            free = available(m, tree, v)
            fields = {}
            for i, d in enumerate(v):
                fields[tree[v[:i]]] = (fst, snd)[int(d)]
            for rank, s in enumerate(free):
                w = h + (rank,)
                r = reply[w]
                if r == 'a':
                    u = g(I)
                elif r == 'b':
                    u = b
                else:
                    t, choices = expand(tree, v, s)
                    u = read(t, choices[r], w)
                fields[s] = const(u)
            return c(*(fields[i] for i in range(m)))
        return read({}, '', ())

    u = lam([arrow(*([P] * m), o)], body)
    validate(u, {b, g})
    assert order(u.ty) == 4 and order(arrow(u.ty, o)) == 5
    return u


def probe(m, tree, ends):
    def emit(fs, v):
        if v not in tree:
            return ends[v]
        return fs[tree[v]](emit(fs, v+'0'), emit(fs, v+'1'))
    return lam([P] * m, lambda *fs: emit(fs, ''))


def observe(m, u, tree, flat=True):
    """Apply a row to a probe with one fresh ground name per hole."""
    holes = [''] if not tree else sorted(
        {w+x for w in tree for x in '01'} - tree.keys())
    # Close b and g outside the hole names. Use their levels to read replies.
    term = lam([o, G] + [o]*len(holes), lambda z, h, *zs:
               replace(u, {b: z, g: h})(probe(m, tree, dict(zip(holes, zs)))))
    k, args = normal(term)[1]
    if k == 1:
        if args == ((len(holes)+2, ()),):
            return 'a'
        # A hole under g cannot become the fresh binder from a closed answer.
        assert not flat
        return 'b'
    assert not args
    return 'b' if k == 0 else holes[k-2]


def all_probes(slots):
    yield {}
    for i in slots:
        sub = list(all_probes([x for x in slots if x != i]))
        for l, r in product(sub, repeat=2):
            yield {'': i, **{'0'+v: s for v, s in l.items()},
                   **{'1'+v: s for v, s in r.items()}}


def printed(m, v, data):
    """Probe for an index. It can only see replies at proper prefixes."""
    tree, w = {}, ''
    for j, rank in enumerate(v, 1):
        tree, choices = expand(tree, w, available(m, tree, w)[rank])
        if j != len(v):
            w = choices[data[v[:j]]]
    return tree, choices


def interleaved(u):
    # The six serial rows for m=2, using two blocks.
    def body(x1, y1):
        return u(lam([P, P], lambda x2, y2:
                     x1(y2(y1(x2(b, b), b), x2(b, b)),
                        y2(x2(b, b), y1(b, b)))))
    check(u(lam([P, P], body)), 0, True)


def alternating(m):
    indices = histories(m)
    rank = {v: j for j, v in enumerate(indices)}
    probes = list(all_probes(list(range(m))))
    # On a fixed-rule query sequence the first index at least t
    # determines the reply, if any.
    paths = []
    for tree in probes:
        v, h, path, t = '', (), [], {}
        while v in tree:
            s = tree[v]
            h += (available(m, t, v).index(s),)
            path.append(rank[h])
            t, choices = expand(t, v, s)
            v = choices[0]
        assert path == sorted(set(path))
        paths.append((path, v))
    table = []
    for j in range(len(indices)):
        u = supply(m, {v: 0 if rank[v] < j else 'a' if rank[v] == j else 'b'
                       for v in indices})
        if m == 2:
            interleaved(u)
        row = [observe(m, u, tree) for tree in probes]
        assert row == ['a' if j in path else 'b' if path and path[-1] > j else v
                       for path, v in paths]
        table.append(row)
    for i in range(len(indices)):
        useful = 0
        for replies in zip(*table[i:]):
            if 'b' in replies or ('a' not in replies and len(set(replies)) == 1):
                continue
            assert replies[0] == 'a'
            assert 'a' not in replies[1:] and len(set(replies[1:])) <= 1
            useful += 1
        assert useful
    print('alternating', m, 'rows', len(table), 'probes', len(probes),
          'typed checks', len(table)*len(probes))


def four_vectors():
    """All four data vectors and sixteen mutually incompatible lists at m=2."""
    words = histories(2)
    assert words == [(0,), (1,), (0, 0), (1, 0), (0, 0, 0), (1, 0, 0)]
    for bits in product(range(2), repeat=4):
        def answer(y, d):
            # Two first replies suffice, since each middle rank is forced.
            i = len(d)
            if i == 2:
                at = bits[2*d[0]+d[1]]
                v = words[4+at]
                tree, _ = printed(2, v, {(at,): d[at], (at, 0): 0})
                return y(probe(2, tree, {w+x: b for w in tree for x in '01'
                                         if w+x not in tree}))
            return y(lam([P, P], lambda x, z:
                         (x, z)[i](answer(y, d+(0,)), answer(y, d+(1,)))))

        for j, (x, y) in enumerate(product(range(2), repeat=2)):
            for flip in (0, 1):
                t = bits[j] ^ flip
                u = supply(2, dict(zip(words, (x, y, 0, 0, 'ab'[t], 'ba'[t]))))
                check(answer(u, ()), 0, not flip)
    print('two slots, 16 lists, 64 hits and 64 reversed misses')


def data_checks(m=3):
    rng = Random(2131)
    words = histories(m)
    for trial in range(8):
        choices = {}
        for v in words:
            _, eligible = printed(m, v, choices)
            i = len(v)
            assert len(eligible) == ((1 << i.bit_length())-1-i or 1 << i.bit_length())
            choices[v] = rng.randrange(len(eligible))
        choices[words[-2]], choices[words[-1]] = ('ab' if trial % 2 else 'ba')
        u = supply(m, choices)
        for v in words:
            t, holes = printed(m, v, choices)
            r = choices[v]
            assert observe(m, u, t) == (r if isinstance(r, str) else holes[r])
    print('data', m, 'typed checks', 8*len(words))


def under_guard():
    rows = [request(s) for s in ('!l,-', 'l!r,-', 'r-,!l')]
    for u in rows:
        def body(xi, yi):
            def at_j(xj, yj):
                return u(lam([P, P], lambda xk, yk:
                             xi(yi(b, b), xj(yi(b, b), yk(xk(b, b), b)))))
            return u(lam([P, P], at_j))
        check(u(lam([P, P], body)), 0, True)
    tested = 0
    for t in all_probes([0, 1]):
        if t:
            assert 'b' in [observe(2, u, t, flat=False) for u in rows]
            tested += 1
    assert tested == 8

    callback = arrow(P, P, o)
    u = lam([callback], lambda c: c(fst, const(g(I))))
    v = lam([callback], lambda c: c(const(c(fst, const(g(I)))), const(g(I))))
    a = lam([P, P], lambda x, y: g(lam([o], lambda z: x(z, z))))
    assert all(exposure(u, j) == exposure(v, j) for j in (0, 1))
    check(u(a), 0, True)
    check(v(a), 0, False)
    print('guards, three hits, eight blocked probes, equal readings, unequal test')


if __name__ == '__main__':
    for m, expected in enumerate(((1, 1), (2, 6), (30, 69), (2861, 5740)), 1):
        last, total, d = sizes(m)
        lower = 1+(d.bit_length()-1)//m
        print('slots, B, C, floor(log2 D*), lower', m, last, total,
              d.bit_length()-1, lower)
        assert (lower, total) == expected
    for m in (1, 2, 3):
        alternating(m)
    four_vectors()
    data_checks()
    under_guard()
