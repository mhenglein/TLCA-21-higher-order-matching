"""Two maximal words and a strict prefix. Bounded checks for zigzag.md."""
from lags import exact, restrict
from one import B, H, T
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, Y, check_row, left, read, right

END = ('h', 0)
A1 = ('a', 1)
BODY = arrow(P, S, P, o, o)
YT = arrow(BODY, o)
RT = arrow(S, arrow(S, o), o)


def pair(n):
    assert n >= 2

    def w(a, b):
        return ((a, 1),) + tuple(x for i in range(2, n+2)
                                 for x in ((a, i), (b, i-1)))
    return w('a', 'b'), w('b', 'a')


def tracks(n):
    a, b = pair(n)
    return a+(END,), b+(END,), (A1,)


def x(i):
    return ('a' if i % 2 else 'b', i)


def blocks(n, m):
    assert 2 <= m <= n
    us = pair(n)
    return {x(i): us[(i+1) % 2][:2*i-1] for i in range(1, m+2)}


def prints(old, new, outputs):
    def emit(w):
        return tuple(dict.fromkeys(a for d in w for a in outputs.get(d, ())))
    for u, v in zip(old, new):
        t = emit(v)
        if u[:len(t)] != t:
            return False
    return emit((A1,))[:1] == (A1,)


def allowed(n, m, omit=None):
    # Alternative check by decreasing allowed pairs, adapting lags.lifts.
    # Each new block can emit an OLD PREFIX with the earlier emissions
    # omitted. The block must obey this on both tracks where shared.
    old, new = pair(n), pair(m)
    uses = {a: [] for a in sorted(set().union(*new))}
    for t, v in enumerate(new):
        for k, a in enumerate(v):
            uses[a].append((t, v[:k]))
    ok = {a: set.intersection(*(set(old[t]) for t, _ in uses[a])) for a in uses}
    if omit is not None:
        ok[omit] = set()
    while True:
        out = {}
        for a in uses:
            prefixes = [(old[t], set().union(*(ok[d] for d in earlier)))
                        for t, earlier in uses[a]]
            acc = []
            while True:
                free = [z for z in sorted(ok[a]) if z not in acc and
                        all(set(w[:w.index(z)]) <= pre.union(acc) for w, pre in prefixes)]
                if not free:
                    break
                acc.extend(free)
            out[a] = tuple(acc)
        nxt = {a: set(v) for a, v in out.items()}
        assert all(nxt[a] <= ok[a] for a in uses)
        if ok == nxt:
            assert prints(old, new, out) == (A1 in ok[A1])
            return A1 in ok[A1]
        ok = nxt


def substitutions():
    pairs = lost = 0
    for n in range(2, 11):
        for m in range(2, 11):
            assert allowed(n, m) == (m <= n)
            if m <= n:
                assert prints(pair(n), pair(m), blocks(n, m))
            pairs += 1
        for i in range(1, n+2):
            assert not allowed(n, n, x(i))
            lost += 1
    print("Independent output closure:", pairs, "size pairs and", lost, "omissions")


def reachable(n):
    goal = tracks(n)
    available = {A1, ('b', 1), END}
    tr = restrict(goal, available)
    rows = {(t, z, exact(w, z), ()) for t, w in enumerate(tr) for z in w}
    assert len(rows) == 7
    for i in range(2, n+2):
        for name in [('a', i), ('b', i)]:
            available.add(name)
            tr = restrict(goal, available)
            updated = set()
            for t, z, safe, bins in rows:
                if name in exact(tr[t], z):
                    updated.add((t, z, safe | {name}, bins+(True,)))
                    updated.add((t, name, safe, bins+(False,)))
                else:
                    updated.add((t, z, safe, bins+(True,)))
            rows = updated
            for t, z, safe, bins in rows:
                assert z not in safe and END not in safe and exact(tr[t], z) <= safe
            for t, w in enumerate(tr):
                for z in w:
                    assert any((j, d, a) == (t, z, exact(w, z))
                               for j, d, a, _ in rows)
    return sorted(rows)


def value(word, target, safe):
    for d in word:
        if d not in safe:
            return H if d == target else B
    return T


def compression(n, rows):
    tr, mapping = tracks(n), blocks(n, n)
    retained = restrict(tr, set(mapping) | {END})
    new = [(2, A1, set(), ())]
    for i in range(2, n+2):
        t = (i+1) % 2
        new.append((t, x(i), exact(retained[t], x(i)), ()))
    new += [(t, END, exact(retained[t], END), ()) for t in (0, 1)]
    assert len(new) == n + 3
    for t, z, safe, _ in rows:
        values = {d: value(w, z, safe) for d, w in mapping.items()}
        values[END] = H
        assert any(t == j and values[d] == H and all(values[u] != B for u in a)
                   for j, d, a, _ in new)
        # The three-row repair, h' always a hit, d implemented by a1.
        assert (t == 1 or value((A1,), z, safe) == H or
                (t == 0 and value((A1,), z, safe) == T))
    return new


def placed(table, word, z):
    for a in reversed(word):
        z = table[a](z)
    return z


def body(y, r, table, h, n):
    # Bind a unary alias exactly once per name.
    def go(letters, ws):
        if letters:
            a = letters[0]
            return r(lam([o], lambda x: table[a](x)),
                     lam([S], lambda v: go(letters[1:], {**ws, a: v})))
        u, v = pair(n)
        return y(lam([P, S, P, o], lambda f, s, k, z:
                     f(ws[A1](s(placed(ws, u[1:], k(z, h)))),
                       placed(ws, v, k(z, h)))))
    return go(sorted(table), {})


def typed(n, rows, size, replacement=None, repair=False, edits=False):
    ab = pair(n)
    old = sorted(set().union(*ab))
    nbin = len(rows[0][-1])

    def build(y, r, u, h, *args):
        table = dict(zip(old, args))
        if edits:
            if repair:
                return y(lam([P, S, P, o], lambda f, v, k, z:
                             f(table[A1](v(k(z, h))), k(z, h))))
            for d in set(old) - set(blocks(n, n)):
                table[d] = I
            return body(y, r, table, h, size)
        if replacement is None:
            return body(y, r, table, h, size)
        # The old body on its original h implements the new common endpoint.
        upgrade = body(y, r, table, h, n)
        if repair:
            return y(lam([P, S, P, o], lambda f, v, k, z:
                         f(table[A1](v(k(z, upgrade))), k(z, upgrade))))
        def slot(d):
            return lam([o], lambda z: placed(table, replacement.get(d, ()), z))
        new = {d: slot(d) for d in set().union(*pair(size))}
        return body(y, r, new, upgrade, size)
    term = lam([YT, RT, Y, o]+[S]*len(old)+[P]*nbin, build)
    assert order(term.ty) == 5 and order(J.ty) == 4

    def trial(t, z, safe, bs):
        def run(b, g, p):
            def host(c):
                if t is None:
                    return g(lam([o], lambda j: c(left, I, left, c(right, I, left, j))))
                if t == 2:
                    return c(left, K(b), K(K(b)), b)
                return c(right if t else left, I, right, b)

            def entry(c):
                if t is None:
                    return c(left, I)
                return c(left, lam([o], lambda z: c(K(K(b)), K(z))))
            return term(lam([BODY], host), lam([S, arrow(S, o)], lambda v, k: k(v)),
                        lam([C], entry), p if z == END else b,
                        *(K(p) if d == z else I if d in safe else K(b) for d in old),
                        *(left if j else K(K(b)) for j in bs))
        return read(run, int(t is not None))

    q = trial(None, None, set(old), (True,)*nbin)
    check_row(q, True)
    # Every original name is tested in the unedited q. Try a private loss.
    if replacement is None and nbin:
        for a in (('a', n+1), ('b', n+1)):
            check_row(trial(None, None, set(old)-{a}, (True,)*nbin), False)
    calls = [trial(*row) for row in rows]
    for call in calls:
        check_row(call, True)
    assert normal(pack([q, calls[0], calls[-1]])) == normal(J)
    return 1+len(calls)


def checks():
    total = negatives = packed = 0
    for n in (2, 3, 4, 5, 6, 8):
        rows = reachable(n)
        small = compression(n, rows)
        three = [(0, END, {A1}, ()), (1, END, set(), ()), (2, A1, set(), ())]
        total += typed(n, rows, n)
        negatives += 2
        total += typed(n, small, n, edits=True)
        total += typed(n, rows, n, blocks(n, n))
        total += typed(n, three, n, edits=True, repair=True)
        total += typed(n, rows, n, {}, repair=True)
        packed += 5
        if n > 2:
            total += typed(n, rows, 2, blocks(n, 2))
            packed += 1
        print("n, reached inside rows, word tests, revised body:", n, len(rows),
              len(small), len(three))
    print(total, "successful rows,", negatives, "negative controls,", packed, "products")


if __name__ == "__main__":
    substitutions()
    checks()
