"""Bounded check of attainment in section 5 for small t,s,m.
Supplies are built as actual nested callback terms (projections at path slots, K_s constants
at unused slots) and evaluated semantically on every pruned probe; 'w' = gI treated as a ground
name (flat supplies, J 28418-28453).  Independent of the RP3 bookkeeping."""

import itertools, sys

if not __debug__:
    raise RuntimeError("Enable assertions (omit -O).")


def forest_nodes(t, s, m):
    nodes = []  # (k, address tuple of child indices)
    for d in range(m):
        for k in range(t):
            for addr in itertools.product(range(s), repeat=d):
                nodes.append((k, addr))
    return nodes  # level order across forest: depth, then callback, then address


def C_formula(t, s, m):
    ds = sorted(len(a) for _, a in forest_nodes(t, s, m))
    P, tot = 1, 0
    for d in ds:
        P *= m - d
        tot += P
    return tot


def histories(t, s, m):
    """all nonempty histories under the shallowest-first rule; a history is a tuple of
    (node, slot) pairs; node = (k, addr)."""
    order = forest_nodes(t, s, m)
    out = []

    def pathslots(hist, node):
        k, addr = node
        used = []
        for i in range(len(addr)):
            anc = (k, addr[:i])
            used.append(dict(hist)[anc])
        return used

    def rec(hist):
        exp = dict(hist)
        nxt = [
            v
            for v in order
            if v not in exp and (len(v[1]) == 0 or (v[0], v[1][:-1]) in exp)
        ]
        if not nxt:
            return
        v = nxt[0]
        used = pathslots(hist, v)
        for a in range(m):
            if a in used:
                continue
            h = hist + ((v, a),)
            out.append(h)
            rec(h)

    rec(())
    return out


def order_histories(hs, m):
    bylen = {}
    for h in hs:
        bylen.setdefault(len(h), []).append(h)
    res = []
    for L in sorted(bylen):
        groups = [[h for h in bylen[L] if h[0][1] == a] for a in range(m)]
        assert len(set(map(len, groups))) == 1
        for r in range(len(groups[0])):
            for a in range(m):
                res.append(groups[a][r])
    return res


def build_rows(t, s, m):
    hs = order_histories(histories(t, s, m), m)
    num = {h: i + 1 for i, h in enumerate(hs)}
    order = forest_nodes(t, s, m)

    def supply(row):
        def resp(hist, F):
            exp = dict(hist)
            nxt = [
                v
                for v in order
                if v not in exp and (len(v[1]) == 0 or (v[0], v[1][:-1]) in exp)
            ]
            if nxt:
                v = nxt[0]
                complete = False
            else:  # fixed remaining leaf: leftmost depth-m leaf of callback 0
                v = (0, (0,) * m)
                complete = True
            k, addr = v
            args = [None] * m
            for i in range(len(addr)):
                a = exp[(k, addr[:i])]
                ci = addr[i]
                args[a] = ("proj", ci)
            for a in range(m):
                if args[a] is None:
                    if complete:
                        args[a] = ("const", "b")  # cannot occur on pruned paths
                    else:
                        h = hist + ((v, a),)
                        n = num[h]
                        val = "w" if n == row else ("b" if n > row else ("call", h))
                        args[a] = ("const", val)

            def slotfun(spec):
                if spec[0] == "proj":
                    return lambda *zs, ci=spec[1]: zs[ci]
                val = spec[1]
                if isinstance(val, tuple):
                    return lambda *zs, h=val[1]: resp(h, F)
                return lambda *zs, val=val: val

            return F[k](*[slotfun(x) for x in args])

        return lambda F: resp((), F)

    return [supply(r) for r in range(1, len(hs) + 1)], len(hs)


def trees(avail, s, names):
    yield ("hole", next(names))
    for a in sorted(avail):
        for kids in itertools.product(
            *[list(trees(avail - {a}, s, names)) for _ in range(s)]
        ):
            yield ("slot", a, kids)


def evaltree(T, slots):
    if T[0] == "hole":
        return T[1]
    return slots[T[1]](*[evaltree(c, slots) for c in T[2]])


def run(t, s, m):
    rows, C = build_rows(t, s, m)
    cnt = itertools.count()
    names = iter(("z%d" % i for i in cnt))
    per = [list(trees(frozenset(range(m)), s, names)) for _ in range(t)]
    probes = list(itertools.product(*per))
    res = []
    for P in probes:
        F = [lambda *sl, T=P[k]: evaltree(T, sl) for k in range(t)]
        res.append([u(F) for u in rows])
    for r in res:
        for i in range(C - 1):
            if r[i] not in ("w", "b"):
                assert r[i + 1] == r[i], (i, r[i], r[i + 1])
    assert C == C_formula(t, s, m)
    # greedy serial minimum on the full list and on every suffix start
    i, steps, maxhit = 0, 0, 0
    while i < C:
        best = 0
        for r in res:
            j = i
            while j < C and r[j] == "w":
                j += 1
            if j == C or (r[j] not in ("w", "b") and all(x == r[j] for x in r[j:])):
                best = max(best, j - i)
        assert best == 1, (i, best)
        maxhit = max(maxhit, best)
        i += best
        steps += 1
    print(
        "t=%d s=%d m=%d  C(formula)=%d  rows=%d  probes=%d  serial min=%d  max rows per step=%d"
        % (t, s, m, C_formula(t, s, m), C, len(probes), steps, maxhit)
    )


for t, s, m in [
    (1, 2, 2),
    (1, 1, 2),
    (1, 1, 3),
    (2, 1, 2),
    (2, 2, 2),
    (3, 1, 2),
    (1, 3, 2),
]:
    run(t, s, m)
