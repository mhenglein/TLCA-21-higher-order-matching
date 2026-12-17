"""Local checks for components.md. Python 3.9+, standard library only."""
from itertools import permutations, product

from replay import I, K, S, arrow, lam, o, order
from rows import P, left, right, read
from simultaneous import BLOCK, C, TYPES
from support import check_row


def data(i, b, g, p):
    miss, fail = K(b), K(K(b))

    def y(c, d):
        return [c(left, lam([o], lambda z: d(z, b)), I),
                c(right, I, I),
                c(fail, K(d(c(left, I, miss), b)), miss),
                c(fail, miss, K(c(left, miss, I))),
                c(right, miss, miss)][i]

    def end(x, s, t, h, u, v):
        return [g(lam([o], lambda z: u(v(s(t(h(x(z, b), b))))))),
                g(lam([o], lambda z: u(v(s(t(h(b, x(b, z)))))))),
                s(u(h(x(p, b), b))),
                v(h(t(x(p, b)), b)),
                h(p, x(p, p))][i]

    return (lam([C, P], y), lam(BLOCK * 2, end), b)


def term(mode):
    def body(y, e, b):
        if mode == 'raw':
            return y(lam(BLOCK, lambda x, s, t:
                     y(lam(BLOCK, lambda h, u, v: e(x, s, t, h, u, v)), x)), left)
        E = e(left, I, I, left, I, I)

        def outer(X, S0, T):
            def first(x, s, t):
                x0 = lam([o, o], lambda l, r: x(*[X(x(l, E), x(E, r))]*2))
                s0 = lam([o], lambda z: s(S0(z)))
                t0 = lam([o], lambda z: t(T(z)))

                def inner(F, U, V):
                    def second(h, u, v):
                        def at_h(l, r):
                            if mode != 'none':
                                l = X(l, l)
                                r = X(r, r)
                            return h(*[F(h(l, E), h(E, r))]*2)

                        def at_u(z):
                            return u(U(S0(z) if mode in ('all', 'only-s', 'cut') else z))

                        def at_v(z):
                            return v(V(T(z) if mode in ('all', 'only-t', 'cut') else z))
                        return e(x0, s0, t0, lam([o, o], at_h),
                                 lam([o], at_u), lam([o], at_v))
                    return y(lam(BLOCK, second), x0)
                return y(lam(BLOCK, inner), K(K(b)) if mode == 'cut' else X)
            return y(lam(BLOCK, first), left)
        return y(lam(BLOCK, outer), left)
    return lam(TYPES, body)


def typed():
    assert TYPES == [arrow(C, P, o), arrow(*(BLOCK * 2), o), o]
    assert [order(t) for t in TYPES] == [4, 3, 1]
    failures = {'raw': (), 'all': (), 'only-s': (3,), 'only-t': (),
                'cut': (0, 2), 'arm': (3,), 'none': ()}
    for mode, errors in failures.items():
        witness = term(mode)
        assert order(witness.ty) == 5
        for i in range(5):
            row = read(lambda *args: witness(*data(i, *args)), int(i >= 2))
            check_row(row, i not in errors)
    print(5*len(failures), 'typed rows')


def paths():
    for k in range(4):
        for letters in permutations('uvlr', k):
            if 'l' not in letters or 'r' not in letters:
                yield ''.join(letters)


def probes():
    count = 0
    for i, j in product((2, 3, 4), range(4)):
        for path in paths():
            wants = [('', 'u', 'ul') if j == 2 else ('',),
                     ('', 'v', 'vl'), ('', 'r')][i-2]
            for endpoint in range(2):
                def body(b, g, p):
                    y, _, _ = data(i, b, g, p)
                    d = [K(K(b)), K(K(p)), left, right][j]

                    def call(f, u, v):
                        z = p if endpoint else b
                        for a in reversed(path):
                            z = {'u': u(z), 'v': v(z), 'l': f(z, b), 'r': f(b, z)}[a]
                        return z
                    return y(lam(BLOCK, call), d)
                # Constant p on d also hits on paths beginning with u at U.
                hit = endpoint and path in wants or i == 2 and j == 1 and path[:1] == 'u'
                check_row(read(body, 1), bool(hit))
                count += 1
    print(count, 'typed probe tests')


def reach(vertices, edges):
    out = {a: {a} for a in vertices}
    for a, b in edges:
        out[a].add(b)
    for a in out:
        for b in out:
            if a in out[b]:
                out[b].update(out[a])
    return out


def marks(records):
    """Singleton components. Bits give siblings hitting the prefix, bit 0 for D."""
    hits, inspect = {}, {}
    for name, paths_at, words in records:
        local = {}
        for t, path in paths_at.items():
            for v, mask in path:
                local[name, v, t] = mask
        hits.update(local)
        lists = [''.join(v for v, _ in p) for p in paths_at.values()] + list(words)
        ancestors = reach('uvlr', [(w[i], w[i-1]) for w in lists for i in range(1, len(w))])
        for c in local:
            inspect[c] = {a for a in local if a[1] in ancestors[c[1]]}
    inherit = reach(hits, [(a, c) for a in hits for c in hits
                           if a[0::2] == c[0::2] and hits[c] & ~hits[a] == 0])
    empty = {a for a in hits if any(hits[c] & 1 for c in inherit[a])}
    edges, marked = set(), set()
    for c in hits:
        for a in inspect[c] - empty:
            for f in hits:
                if f[1] in 'lr' and a[2] == f[2]:
                    edges.add((c, f))
                    if c not in inherit[a]:
                        marked.add((c, f))
    reachable = reach(hits, edges)
    internal = {e for e in marked if e[0] in reachable[e[1]]}
    return len(hits), len(edges), len(marked), len(internal)


def graphs():
    # All shortened paths for the three inside indices, allowing both unary orders on W.
    # U through u,l hits for d=H,L. V through v,l and T through r hit on every d.
    rows = {'U': [('u', 6), ('l', 6)], 'V': [('v', 15), ('l', 15)], 'T': [('r', 15)]}
    records = []
    for m, n, k in product(range(3), range(3), range(2)):
        paths_at = {t: rows[t][:h] for t, h in zip('UVT', (m, n, k))}
        records.append(((m, n, k), paths_at, ('uv', 'vu')))
    result = marks(records)
    print(len(records), 'records. Coordinates, arrows, marked, internal marked:', result)
    assert result == (45, 180, 72, 0)
    # Two different costs at the shared arm in alternating records.
    a = ('A', {'U': [('l', 6)], 'V': [('l', 15)]}, ())
    b = ('B', {'U': [('l', 15)], 'V': [('l', 6)]}, ())
    assert marks([a]) == (2, 2, 1, 0)
    assert marks([a, b]) == (4, 8, 4, 4)


def alternating(n=24):
    """Abstract histories only. Compare at the unique vertex on both indices."""
    cert, cost = {}, {}
    record = ['Z'] + ['A' if j % 2 else 'B' for j in range(1, n)]
    for j in range(n):
        active = 1 - j % 2
        for t in (0, 1):
            cost[j, t] = cert[j-1, t] if j and t == active else set()
        replay = {i for i in range(j) if record[i] == record[j]
                  and all(cost[i, t] <= cost[j, t] for t in (0, 1))}
        assert not replay
        for t in (0, 1):
            cert[j, t] = cost[j, t] | {(j, t)} | {(i, t) for i in replay}
            assert len(cert[j, t]) == 1 + int(j > 0 and t == active)
        for i in range(j):
            assert not all((i, t) in cert[j, t] for t in (0, 1))
    print(n, 'successive new labels on the abstract alternating history')


if __name__ == '__main__':
    typed()
    probes()
    graphs()
    alternating()
