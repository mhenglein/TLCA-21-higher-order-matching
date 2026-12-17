"""Small controls for reply_inputs.md. Python 3.9+, standard library."""
from collections import Counter
from itertools import permutations, product

import choice_order as old
import paid_path as pp
from bare import const
from branch_sites import D, H, L, R, trees
from first_child import nodes, spine, sub
from replay import G, I, J, K, S, lam, normal, o, order, pack
from rows import C as CZ, P, Y as Z, left, right, read
from support import check_row


def y_at(t, b):
    if t == "V":
        return pp.supply("E", b)
    if t in "NTBW":
        return old.data(t, b, lam([S], lambda _: b))[2]
    miss = K(b)

    def body(c):
        if t == "A":
            hidden = lam([o], lambda w: c(left, I, K(w), miss))
            return c(left, K(c(right, I, miss, hidden)), miss, miss)
        if t == "U":
            hidden = K(c(left, I, miss, K(c(right, I, I, miss))))
            return c(left, K(c(right, I, hidden, miss)), miss, miss)
        if t == "E":
            return c(right, K(c(left, miss, K(c(right, I, miss, miss)), miss)), miss, miss)
        raise ValueError(t)
    return lam([pp.C], body)


def probes(t, letters):
    def use(f, r, s, v):
        a = f
        for k in reversed(letters):
            a = (r, s, v)[k](a)
        return a

    def probe(b, l, r):
        return y_at(t, b)(lam(pp.ST, lambda f, *rest: use(f(l, r), *rest)))

    def after(b, g, i):
        x = lam(pp.ST, lambda f, *rest: use(
            g(lam([o], lambda z: f(z, b) if i == L else f(b, z))), *rest))
        return y_at(t, b)(x)

    name = normal(lam([o]*3, probe))[1]
    direction = {(0, ()): D, (1, ()): L, (2, ()): R}[name]
    for i in (L, R):
        check_row(read(lambda b, g, _: after(b, g, i), 0), direction == i)
    return direction


PROBES = {}


def first_tests():
    totals = Counter()
    for t in "NTBWAUEV":
        for k in range(4):
            for u in permutations(range(3), k):
                out = PROBES[t, u] = probes(t, u)
                if out != D:
                    totals[t, out] += 1
    return totals


def inputs(t, b, g, h):
    def supply(tgt):
        def body(x, u, a, f, r, s, v):
            if t in "01":
                if int(t) == tgt:
                    return r(f(x(s(b), b), g(v)))
                return g(lam([o], lambda w: x(f(w, b), b)))
            if t == "B":
                return g(lam([o], lambda w: x(b, f(b, w))))
            if t == "W":
                return r(f(b, a))
            if t == "U":
                return r(f(x(b, v(b)), u(s(a))))
            if t == "E":
                return f(s(b), r(a))
            raise ValueError(t)
        return lam([P, S, o, *pp.ST], body)

    def start(c):
        if t == "U":
            return c(const(2, b), K(c(right, I)))
        return c(right if t == 'B' else left, K(b))

    gate = lam([S], lambda k: g(k) if t in "UWE" else k(b))
    y = y_at("A" if t in "01" else t, b)
    return gate, lam([CZ], start), y, supply(h)


def trial(double=False):
    def term(b, d, z, y, m):
        def inner(a, x, u):
            call = m(x, u, a)
            if not double:
                return y(call)

            def place(*saved):
                def again(*new):
                    star = m(x, I, b)
                    return call(*pp.mix(saved, new, "y", call, star, y, y(call)))
                return y(lam(pp.ST, again))
            return y(lam(pp.ST, place))
        return d(lam([o], lambda a: z(lam([P, S], lambda x, u: inner(a, x, u)))))

    answer = lam([o, G, Z, pp.Y, pp.M], term)
    assert order(answer.ty) == 5
    count = 0
    for h in (0, 1):
        rows = [read(lambda b, g, _: answer(b, *inputs(t, b, g, h)), 0) for t in "01BUWE"]
        for row in rows:
            check_row(row, True)
            count += 1
        assert normal(pack(rows)) == normal(J)
    return count


def visits(t, tree):
    loc = tuple(nodes(tree))

    def tagged(b, *letters):
        mark = dict(zip(loc, letters))

        def call(*args):
            def visit(m, w=()):
                if isinstance(m, tuple):
                    z = args[m[0]](*(visit(u, w+(i,)) for i, u in enumerate(m[1:], 1)))
                else:
                    z = b
                return mark[w](z)
            return visit(tree)

        return y_at(t, b)(lam(pp.ST, call))

    v = normal(lam([o]+[S]*len(loc), tagged))[1]
    result = []
    while v[1]:
        result.append(loc[v[0]-1])
        v, = v[1]
    assert v == (0, ())
    return tuple(result)


def pairs(tree, word):
    chosen = spine(word)
    limit = word.index(chosen)
    out = set()
    for stop in word[:limit]:
        assert isinstance(sub(tree, stop), tuple)
        for j, (i, h) in enumerate(zip(stop, chosen)):
            if i != h:
                assert sub(tree, stop[:j])[0] == 0
                out.add((i+1, h+1))
                break
    return out


def ordinary():
    stats = Counter()
    for t, tree in product("NTBWAUEV", trees(pp.AR, inside=False)):
        word = visits(t, tree)
        way = spine(word)
        stats["trees"] += 1
        path = ()
        for i in way:
            s = sub(tree, path)[0]
            if s == 0:
                u = tuple(sub(tree, path[:k])[0]-1 for k in range(len(path)))
                assert PROBES[t, u] == i+1
                stats["projecting paths"] += 1
            path += (i,)
        for pair in pairs(tree, word):
            stats[t, pair] += 1
    return stats


def sample():
    p = (0, (1, D), (2, D))
    q = (1, (0, (3, D), (2, D)))
    r = (0, (2, D), (1, D))
    w = (1, (0, D, D))
    for t, tree, why in (("N", p, (R, L)), ("U", q, (L, R)), ("E", r, (L, R)), ("W", w, None)):
        word = visits(t, tree)
        assert pairs(tree, word) == ({why} if why else set())
        print(t, word, spine(word))



def extra_cycle():
    def test(q, h, b, g):
        here = "T" if q in "01" else q
        y = y_at(here, b)
        gate = lam([S], lambda k: g(k) if q in "NW" else k(b))

        def body(t, f, r, s, v):
            if q == "N":
                return f(r(t), s(b))
            if q == "W":
                return r(f(b, t))
            if q == "V":
                return r(f(b, g(I)))
            if q == "B":
                return g(lam([o], lambda w: f(b, w)))
            if int(q) == h:
                return f(g(s), r(b))
            return g(lam([o], lambda w: f(w, b)))

        return gate(lam([o], lambda t: y(lam(pp.ST, lambda *fs: body(t, *fs)))))

    for h in (0, 1):
        rows = [read(lambda b, g, _: test(q, h, b, g), 0) for q in "01BNWV"]
        for row in rows:
            check_row(row, True)
        assert normal(pack(rows)) == normal(J)
    return 12


def exact_prices():
    checked = 0
    low = {(0, L): True, (0, D): False, (0, R): False,
           (1, R): True, (1, D): False, (1, L): False}
    for (where, direction), expected in low.items():
        def price(b, g, p):
            t = ("0", "U")[where]
            _, _, _, m = inputs(t, b, lam([S], lambda _: b), 0)
            projection = {L: left, R: right, D: const(2, b)}[direction]
            r, s, v = (I, K(p), K(b)) if t == "0" else (I, K(b), K(p))
            return m(projection, I, b, left, r, s, v)
        check_row(read(price, 1), expected)
        checked += 1
    return checked


def reduced_graph():
    # Two records, one required pair each. Test the earlier f on the
    # later support. The fixed global replies have been excluded by the
    # relations in the note for the second instance.
    for extended in (False, True):
        act = "A" if extended else "T"
        pending = "U" if extended else "N"
        arms = {k: {d for (t, _), d in PROBES.items() if t == k and d} for k in [act, pending]}
        for simple in (True, False):
            edges = set()
            for new in (0, 1):
                for previous in (0, 1):
                    if previous == new:
                        continue  # the needed before class was itself early
                    need = arms[act] | arms[pending]
                    if simple or len(need) > 1:
                        edges.add((previous, new))
            assert bool(old.ranks(2, edges)) == (not extended and not simple)


if __name__ == "__main__":
    tests = first_tests()
    assert len(PROBES) == 128
    assert {(a, u, v) for (a, u), v in PROBES.items() if v} == {
        ("N", (), L), ("T", (), L), ("W", (0,), R), ("B", (), R),
        ("A", (), L), ("A", (0,), R), ("U", (), L), ("U", (0,), R), ("E", (), R),
        ("V", (), L), ("V", (0,), R)}
    print("successful first readings", tests)
    print("cycle example", old.cycle(), extra_cycle(), "extra rows", trial(), trial(True))
    print("price tests", exact_prices())
    stats = ordinary()
    for t in "BWV":
        assert not any(stats[t, pair] for pair in [(L, R), (R, L)])
    print("inside tests", stats)
    sample()
    reduced_graph()
