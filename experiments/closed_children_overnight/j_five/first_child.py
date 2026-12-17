"""Small typed and combinatorial controls for first_child.md. Python 3.9+."""
from collections import Counter
from functools import lru_cache
from itertools import product

from bare import const, proj
from branch_sites import D, H, L, R, at, trees
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, read
from support import check_row


TYPES = P, P, S
N = 2, 2, 1
C = arrow(*TYPES, o)
Y = arrow(C, o)
LEFT, RIGHT = proj(2, 0), proj(2, 1)
NESTED, LATE, DIRECT, REFLECT, TWICE = range(5)

# Natural tests for which two slots can both branch.
RUN = (0, (2, (1, H, D)), (1, D, (2, D)))
SHORT = (0, H, D)
ROOT = ()
MISSES = D, D, D


def actual(mode, b):
    def body(c):
        if mode == NESTED:
            tail = c(LEFT, LEFT, I)
            return c(LEFT, const(2, b), K(c(RIGHT, RIGHT, K(tail))))
        if mode == TWICE:
            tail = c(LEFT, RIGHT, K(c(LEFT, LEFT, I)))
            return c(LEFT, LEFT, K(c(RIGHT, const(2, b), K(tail))))
        if mode == LATE:
            middle = lam([o, o], lambda x, _: c(RIGHT, RIGHT, K(x)))
            return c(LEFT, middle, K(b))
        if mode == DIRECT:
            return c(LEFT, RIGHT, I)
        return c(RIGHT, LEFT, I)
    return lam([C], body)


def term(tree, b, p, guard=None):
    def body(*args):
        def rec(t, path=ROOT):
            if isinstance(t, tuple):
                z = args[t[0]](*(rec(t[i], path+(i,)) for i in range(1, len(t))))
            else:
                z = p if t == H else b
            return z if guard is None else guard[path](z)
        return rec(tree)
    return lam(TYPES, body)


def probe(y, m, big, s, zs, all_uses=False):
    def marked(*u):
        def arg(r, n):
            if s == r:
                return const(n, u[s](*zs))
            if all_uses:
                return u[r]

            def adjust(*vs):
                back = m(*u)
                return big[r](*(u[r](*(vs[j] if j == k else back
                                          for k in range(n))) for j in range(n)))
            return lam([o]*n, adjust)
        return m(*(arg(r, n) for r, n in enumerate(N)))
    return y(lam(TYPES, marked))


def double(y, main, a, bad_reply=False):
    def outer(*big):
        def inner(*small):
            fresh = main(*small)
            common = (main if bad_reply else a)(*big)

            def changed(s, n):
                def evaluate(*zs):
                    def arm(i):
                        markers = tuple(fresh if j == i else common for j in range(n))
                        g = probe(y, main, big, s, markers)
                        return small[s](*(zs[i] if i == k else g for k in range(n)))
                    saved = big[s](*(arm(i) for i in range(n)))
                    return small[s](*([saved]*n))
                return lam([o]*n, evaluate)
            return main(*(changed(s, n) for s, n in enumerate(N)))
        return y(lam(TYPES, inner))
    return y(lam(TYPES, outer))


def typed():
    assert [order(t) for t in [C, Y, J.ty, arrow(Y, C, o)]] == [3, 4, 4, 5]
    for all_uses in (False, True):
        def inspect(b, l, r):
            big = LEFT, LEFT, I
            return probe(actual(NESTED, b), term(RUN, b, b), big, 1,
                         (l, r), all_uses)
        assert normal(lam([o]*3, inspect))[1] == (1+int(all_uses), ())

    # Under g, only the first arm of r can transmit x here.
    def late(b, g, p, cut=False):
        def main(f, r, u):
            return f(g(lam([o], lambda x: r(x, b))), b if cut else r(b, u(b)))
        return lam(TYPES, main)

    def trial(b, g, p, mode, doubled):
        if mode == LATE:
            m = late(b, g, p)
        else:
            def body(f, r, u):
                if mode == DIRECT:
                    return g(lam([o], lambda x: f(r(b, x), b)))
                return g(lam([o], lambda x: f(b, r(x, b))))
            m = lam(TYPES, body)
        y = actual(mode, b)
        # The placement uses the marked reply only inside. At LATE
        # the common dark callback can be the erasure of the main one.
        return double(y, m, m) if doubled else y(m)

    hits = []
    for mode, doubled in product((LATE, DIRECT, REFLECT), (False, True)):
        row = read(lambda *args: trial(*args, mode, doubled), 0)
        check_row(row, True)
        if doubled:
            hits.append(row)
    assert normal(pack(hits)) == normal(J)

    def cut(b, g, p):
        return actual(LATE, b)(late(b, g, p, True))
    check_row(read(cut, 0), False)

    def old(b, g, p, bad):
        return double(actual(NESTED, b), term(SHORT, b, p), term(RUN, b, p), bad)
    for bad in (False, True):
        row = read(lambda *args: old(*args, bad), 1)
        # With the short callback in both holes the actual double call
        # need not force the extra saved stop. Check that stop directly.
        check_row(row, True)
        def stop(b, g, p):
            c = term(SHORT if bad else RUN, b, p)
            return c(RIGHT, const(2, p), K(b))
        check_row(read(stop, 1), not bad)
    return "2 address probes, 7 before, 4 inside, one three-row product"


def nodes(tree, path=ROOT):
    yield path
    if isinstance(tree, tuple):
        for i, child in enumerate(tree[1:], 1):
            yield from nodes(child, path+(i,))


def sub(tree, w):
    for i in w:
        tree = tree[i]
    return tree


def edit(tree, path, item):
    if not path:
        return item
    i, suffix = path[0], path[1:]
    return tree[:i]+(edit(tree[i], suffix, item),)+tree[i+1:]


@lru_cache(None)
def trace(mode, tree):
    """Words of paths, then an endpoint. A slot may re-enter the callback."""
    def invoke(*values):
        def rec(t, w=ROOT):
            if not isinstance(t, tuple):
                return (w,), t
            x = values[t[0]]
            if x is None:  # Supply for the slot r of the LATE input.
                rest, end = invoke(R, R, rec(t[1], w+(1,)))
            elif isinstance(x, tuple):
                rest, end = x
            elif x < L:
                rest, end = (), x
            else:
                rest, end = rec(t[x-1], w+(x-1,))
            return (w,)+rest, end
        return rec(tree)
    if mode == TWICE:
        tail = invoke(L, R, invoke(L, L, L))
        return invoke(L, L, invoke(R, D, tail))
    if mode == LATE:
        return invoke(L, None, D)
    if mode == NESTED:
        return invoke(L, D, invoke(R, R, invoke(L, L, L)))
    return invoke(L, R, L) if mode == DIRECT else invoke(R, L, L)


def typed_traces():
    count = 0
    for mode, tree in product(range(5), trees(N)):
        names = tuple(nodes(tree))

        def reading(b, p, *guards):
            return actual(mode, b)(term(tree, b, p, dict(zip(names, guards))))

        ground = normal(lam([o, o]+[S]*len(names), reading))[1]
        path = []
        while ground[1]:
            path.append(names[ground[0]-2])
            ground, = ground[1]
        assert trace(mode, tree) == (tuple(path), ground[0])
        count += 1
    return count


def spine(word):
    w = ROOT
    assert word[0] == w
    while True:
        child = next((v for v in word if v[:-1] == w and v), None)
        if child is None:
            return w
        w = child


def point(t, w, stop=False):
    v = list(MISSES)
    for a in w:
        v[t[0]] = a+1
        t = t[a]
    if stop:
        v[t[0]] = H
    return tuple(v)


@lru_cache(None)
def visit_list(tree, through):
    positions, end = through[:-1], through[-1]
    stops = frozenset(point(tree, w, True) for w in positions)
    return sorted(stops | {point(tree, end)})


def first_choice(word, w):
    return next((v[-1]+1 for v in word if v and v[:-1] == w), H)


@lru_cache(None)
def checked_list(mode, tree, through):
    # Check the exact generated tests on all 48 slot assignments.
    choices = visit_list(tree, through)
    seen = set(through)

    def clipped(t, path):
        if path not in seen:
            return D
        if path == through[-1]:
            return H
        return (t[0],)+tuple(clipped(k, path+(j,)) for j, k in enumerate(t[1:], 1))

    lower = clipped(tree, ROOT)
    assert trace(mode, lower)[1] == H
    for v in product(range(4), range(4), range(3)):
        met = any(all(a == D or b == H or a == b for a, b in zip(u, v))
                  for u in choices)
        assert bool(at(lower, v)) == met
    return tuple(choices)


def prologue(mode, common, c, stats):
    word, _ = trace(mode, common)
    old, end = trace(mode, c)
    if end != H:
        return
    assert word[:len(old)] == old
    stats["successful pairs"] += 1
    e = spine(word)
    saved = checked_list(mode, common, word[:word.index(e)+1])
    path = point(common, e)
    see = set()

    for alpha in saved:
        shorter = old
        for d in range(len(e)):
            w, child = e[:d], e[:d+1]
            s = sub(common, w)[0]
            if alpha[s] < L:
                break
            if alpha[s] != path[s]:
                if child in old:
                    shorter = old[:old.index(child)+1]
                break

        fresh = checked_list(mode, c, shorter)
        for beta in fresh:
            stats["pairs of tests"] += 1
            promised = list(MISSES)
            t, w = c, ROOT
            while isinstance(t, tuple):
                s = t[0]
                a, b = alpha[s], beta[s]
                if b < L:
                    assert b == H
                elif a < L:
                    assert a == H
                elif a == b:
                    assert path[s] == a
                    promised[s] = a
                    w += (a-1,)
                    t = t[a-1]
                    continue
                else:
                    assert w == e[:len(w)]
                    reply = first_choice(old, w)
                    if reply == a:
                        stats["fresh"] += 1
                        assert at(c, beta) == H
                    elif reply != H:
                        stats["saved"] += 1
                        assert reply == b and at(common, alpha) == H
                        see.add((s, w))
                        if at(c, alpha) != H:
                            stats["common only"] += 1
                    else:
                        stats["probe hit"] += 1
                promised[s] = H
                break
            assert at(c, promised) == H
    if len(see) > 1:
        stats["several positions"] += 1


def positions():
    stats = Counter()
    for mode, common in product(range(5), trees(N)):
        # Single pruning at every address, including unchanged copies.
        # The limit is structural and independent of observed successes.
        for w in nodes(common):
            for c in set(edit(common, w, v) for v in [H, D]):
                prologue(mode, common, c, stats)
    prologue(NESTED, RUN, SHORT, stats)
    two = (0, (1, (2, H), (2, D)), (2, D))
    prologue(TWICE, two, (0, (1, H, D), D), stats)
    return stats


def recover(mode, tree, target, raw, b, zs):
    """Execute section 4 by editing one syntactic address per marked call."""
    y = actual(mode, b)

    def run(t, path):
        def marked(*vs):
            def rec(q, w):
                if w == path:
                    if isinstance(t, tuple):
                        arms = zs if t[0] == target else [
                            run(child, w+(j,)) for j, child in enumerate(t[1:], 1)]
                        return vs[t[0]](*arms)
                    return vs[target](*zs)
                if not isinstance(q, tuple):
                    return b
                head = raw if q[0] == 3 else vs[q[0]]
                return head(*(rec(k, w+(j,)) for j, k in enumerate(q[1:], 1)))
            return rec(tree, ROOT)
        if isinstance(t, tuple) and t[0] == 3:
            return raw(*(run(child, path+(j,)) for j, child in enumerate(t[1:], 1)))
        return y(lam(TYPES, marked))
    return run(tree, ROOT)


def directions():
    # A raw binary head controls a late and an ordinary direction at one t.
    before = (0, D, (1, D, (2, D)))
    ordinary = (1, (2, D), D)
    tree = (3, before, ordinary)
    for i, h in enumerate((LEFT, RIGHT)):
        def trial(b, z, w):
            return recover(LATE, tree, 1, h, b, (z, w))
        assert normal(lam([o]*3, trial))[1] == (1+i, ())
    assert spine(trace(LATE, ordinary)[0]) == (2,)
    n = 0
    for mode in (NESTED, LATE, TWICE):
        for t in trees(N)[::17]:
            if t == D or t == H:
                continue
            dark = darken(t)
            e = spine(trace(mode, dark)[0])
            for s, wanted in enumerate(point(dark, e)):
                if wanted >= L and s < 2:
                    # Both occurrences are intentional, including the raw root.
                    def check(b, z, w):
                        return recover(mode, (3, dark, ordinary), s, LEFT, b, (z, w))
                    assert normal(lam([o]*3, check))[1] == (wanted-1, ())
                    n += 1
    return n


def darken(t):
    return (t[0],)+tuple(darken(c) for c in t[1:]) if isinstance(t, tuple) else D


def split(mode, flag):
    """A query available at just the two re-entrant inputs."""
    def run(b, g, p):
        def give(head):
            def body(f, r, u):
                if mode == NESTED:
                    return f(u(b), head(lam([o], lambda x: r(b, x))))
                if mode == LATE:
                    return f(head(lam([o], lambda x: r(x, b))), r(b, u(b)))
                if mode == DIRECT:
                    return head(lam([o], lambda x: f(r(b, x), b)))
                return head(lam([o], lambda x: f(b, r(x, b))))
            return lam(TYPES, body)

        q = (LEFT, RIGHT, const(2, b), const(2, b))[mode]
        y = actual(mode, b)
        cut = lam([S], lambda _: b)
        main = give(cut if flag == "side" else g)
        side = give(cut if flag == "main" else g)
        if flag == "original":
            return y(main)

        def outer(*big):
            def inner(*small):
                def cell(s, n):
                    def reply(i):
                        # On the LATE input only f is read on the way to g.
                        right = main(*small) if (s, i) == (0, 0) else main(*big)
                        return q(side(*big), right)

                    def act(*zs):
                        def arm(i):
                            return small[s](*(zs[i] if i == j else reply(i)
                                              for j in range(n)))
                        return big[s](*(arm(i) for i in range(n)))
                    return lam([o]*n, act)
                return main(*(cell(s, n) for s, n in enumerate(N)))
            return y(lam(TYPES, inner))
        return y(lam(TYPES, outer))
    return read(run, 0)


def split_tests():
    for mode, flag in product(range(4), ("original", "both", "side", "main")):
        expected = flag in ("original", "both") or ((mode == NESTED) == (flag == "side"))
        check_row(split(mode, flag), expected)
    assert normal(pack([split(mode, "both") for mode in range(4)])) == normal(J)
    return "16 rows, one four-row product"


if __name__ == "__main__":
    print(typed())
    print(split_tests())
    n = directions()
    assert n == 270
    print(n, "marked direction checks beyond the raw pair")
    count = typed_traces()
    assert count == 6140
    print(count, "typed traces")
    results = positions()
    assert results == {"pairs of tests": 347073, "successful pairs": 36814,
                       "fresh": 12364, "saved": 3620, "several positions": 177,
                       "common only": 4}
    print(results)
