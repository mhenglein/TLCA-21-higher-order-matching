"""Finite checks for slot_graph.md. Python 3.9 and the local typed checker."""
from functools import lru_cache
from itertools import permutations, product

from mask_graph import bits, letters
from replay import I, K, S, arrow, lam, o, order
from rows import C, P, left, read, right
from support import check_row

# D=0, H=1, L/I=2, R=3. Slot 0 is binary. 1,2 are unary.
D, H, L, R = range(4)
X, U, V = range(3)
Y0, Y1, G, EXTRA, WRONG = range(5)
SLOTS = X, U, V
ARITY = 2, 1, 1


@lru_cache(None)
def trees(slots):
    # All reduced first-order trees over these slots, b and p.
    ts = [D, H]
    for s in slots:
        sub = trees(tuple(i for i in slots if i != s))
        ts.extend((s,)+cs for cs in product(sub, repeat=ARITY[s]))
    return tuple(ts)


def run(tree, vals):
    trace = []
    while isinstance(tree, tuple):
        v = vals[tree[0]]
        if v < L:
            return v, tuple(trace)
        trace.append(tree[0])
        tree = tree[v-1]
    return tree, tuple(trace)


def probe(seq):
    tree = H
    for s in reversed(seq):
        tree = (s, tree, D) if s == X else (s, tree)
    return tree


def call(kind, c, d, e):
    a, b = tuple((D, H, L, D)[v] for v in (d, e))
    if kind == WRONG:
        return run(c, (R, a, b))[0]
    if kind == G:
        return run(c, (run(c, (L, a, b))[0], D, D))[0]
    if kind == Y1:
        value = (D, H, run(c, (L, D, L))[0], D)[e]
        return run(c, (D, D, value))[0]
    value = (D, H, run(c, (L, L, D))[0], int(kind == EXTRA))[d]
    return run(c, (D, value, D))[0]


def path_ok(kind, seq):
    return bool(call(kind, probe(seq), L if U in seq else D, L if V in seq else D))


def paths():
    return [p for n in range(4) for p in permutations(SLOTS, n)]


def tables():
    count = hits = checks = old_fails = fails = 0
    tags = set()
    for kind, c, d, e in product(range(5), trees(SLOTS), range(4), range(4)):
        count += 1
        if not call(kind, c, d, e):
            continue
        hits += 1
        up = tuple((D, H, L, H)[v] for v in (d, e))
        ok, walk = run(c, (L, *up))
        if kind == WRONG:
            fails += not ok
            continue
        assert ok
        old = tuple((D, H, L, D)[v] for v in (d, e))
        if not run(c, (L, *old))[0]:
            assert kind == EXTRA
            old_fails += 1
        for k in range(len(walk)+1):
            seq = walk[:k]
            assert path_ok(kind, seq)
            for j, v in ((U, d), (V, e)):
                if j in seq:
                    assert v == L
            tags.add((kind, seq))
            checks += 1
    assert (count, hits, checks, old_fails, fails) == (12000, 2038, 2016, 96, 210)
    assert tags == {(kind, p) for kind in range(4) for p in paths() if path_ok(kind, p)}
    return len(trees(SLOTS)), count, hits, checks, old_fails, fails


# t0 reads U then possibly X, t1 reads V then possibly X,
# t2,t3 read X then can use either or both unaries.
WORDS = ((1, 0), (2, 0), (0, 3, 1), (0, 4, 2))
Z_MASKS = (6, 9)


def cheap(s):
    seen = bits(t for t, w in enumerate(WORDS) if bits(w) & s)
    return any(not seen & mask for mask in (3, *Z_MASKS))


def order_at(w, row):
    result = []
    for j in w:
        for s in row[j]:
            if s not in result:
                result.append(s)
    return tuple(result)


def plans_y():
    # At position 0 the list is empty or X, since both rows visit it.
    # Any letter used at both t0 and t1 can mention neither U nor V.
    options = [tuple(p for p in paths()
                     if (j not in WORDS[0] or V not in p)
                     and (j not in WORDS[1] or U not in p))
               for j in range(5)]
    for row in product(*options):
        orders = [order_at(w, row) for w in WORDS]
        if all(path_ok(kind, seq[:k])
               for seq, kind in zip(orders, (Y0, Y1, G, G))
               for k in range(len(seq)+1)):
            yield row


def plans_z(mask):
    for row in product(((), (X,), (U,), (X, U), (U, X)), repeat=5):
        def ok(t, w):
            seen = order_at(w, row)
            if mask >> t & 1:
                return not seen or seen[0] == U
            return U not in seen
        if all(ok(t, w) for t, w in enumerate(WORDS)):
            yield row


def effect(row, root, slots):
    if root and row[0][:1] != (X,):
        return None
    cover = bits(j for j, v in enumerate(row) if X in v)
    needs = frozenset(bits(j for j, v in enumerate(row) if s in v) for s in slots)
    return cover, frozenset(s for s in needs if not cheap(s))


def search():
    # The sole terminal position requiring B is 0.
    assert not cheap(1)
    rows = [(v, (U, V)) for v in plans_y()]
    for e in Z_MASKS:
        rows.extend((v, ()) for v in plans_z(e))
    root = {effect(v, True, s) for v, s in rows}
    root.discard(None)
    assert root
    stage = {q for x, q in root}
    assert min(map(len, stage)) == 2
    steps = {effect(v, False, s) for v, s in rows}
    counts = [len(stage)]
    seen = set()
    while frozenset() not in stage:
        seen |= stage
        following = set()
        for q, (cover, needs) in product(stage, steps):
            paid = {s for s in q if s & ~cover == 0}
            if paid:
                following.add((q-paid) | needs)
        stage = following - seen
        assert stage
        counts.append(len(stage))
    assert (len(rows), len(root), counts) == (1300, 256, [16, 56, 81])
    return len(rows), len(root), counts


CB = arrow(P, S, S, o)
ZTYPE, YTYPE = arrow(C, o), arrow(CB, P, P, o)
FTYPE = arrow(P, S, S, S, S, o)
TYPES = (ZTYPE, ZTYPE, YTYPE, FTYPE, o)


def data(i, extra, b, g, p):
    z, m = K(b), K(K(b))
    t = i-2

    def root(mask):
        def apply(c):
            if t < 0:
                return c(left, I) if i == 0 else c(right, z)
            return c(m, K(c(left, I))) if mask >> t & 1 else c(left, z)
        return lam([C], apply)

    def y(c, d, e):
        a, h = (lam([o], lambda v, q=q: q(v, b)) for q in (d, e))
        if i == 0:
            return c(left, a, h)
        if i == 1:
            return c(lam([o, o], lambda l, r: d(b, e(b, r))), z, z)
        if t == 0:
            return c(m, K(d(c(left, I, z), p if extra else b)), z)
        if t == 1:
            return c(m, z, K(e(c(left, z, I), b)))
        return c(K(K(c(left, a, h))), z, z)

    def end(x, a, h, u, v):
        if i == 0:
            return g(lam([o], lambda w: a(h(u(v(x(w, b)))))))
        if i == 1:
            return g(lam([o], lambda w: x(b, w)))
        w = p
        for j in reversed(WORDS[t]):
            w = x(w, b) if j == 0 else (a, h, u, v)[j-1](w)
        return w

    return (root(6), root(9), lam([CB, P, P], y), lam([P, S, S, S, S], end), b)


def example(a, b, omit=0):
    def enter(za, zb, y, f, spare):
        def one(xa, ua):
            def two(xb, ub):
                links = (xa, xb, left, right)
                def inside(x, u, v):
                    hs = (u, v, ua, ub)
                    return f(x, *(I if omit >> j & 1 else h for j, h in enumerate(hs)))
                return y(lam([P, S, S], inside), links[a], links[b])
            return zb(lam([P, S], two))
        return za(lam([P, S], one))
    return lam(TYPES, enter)


def typed():
    from support import exact
    n = 0
    for extra in (False, True):
        for a, b, omit in [(i, j, 0) for i in range(4) for j in range(4)] + [
                (0, 1, i) for i in range(1, 16)]:
            x = example(a, b, omit)
            assert x.ty == arrow(*TYPES, o) and order(x.ty) == 5
            result = []
            for i in range(6):
                row = read(lambda *env: x(*data(i, extra, *env)), int(i >= 2))
                yes = exact(row)
                check_row(row, yes)
                result.append(yes)
                n += 1
            assert all(result) == ((a, b, omit) == (0, 1, 0)), (extra, a, b, omit, result)
    assert n == 372
    return n


if __name__ == "__main__":
    print("tables, cases, hits, paid prefixes, cold failures, rejected hits", tables())
    print("order records, root effects, successive demand counts", search())
    print("typed rows including edits", typed())
