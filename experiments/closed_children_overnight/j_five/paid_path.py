"""Finite controls for paid_path.md. Python 3.9+, standard library."""
from collections import Counter
from functools import lru_cache
from itertools import product

from bare import const
from branch_sites import D, H, L, R, at, trees
from first_child import nodes, spine, sub
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C as CZ, P, Y as Z, left, read, right
from support import check_row


AR = (2, 1, 1, 1)
ST = (P, S, S, S)
C = arrow(*ST, o)
Y = arrow(C, o)
M = arrow(P, S, o, C)
MODES = "NTABWE"


def supply(index, b):
    d = K(b)
    if index == "N":
        return lam([C], lambda c: c(left, K(c(right, d, K(c(left, I, d, d)), d)), d, d))
    if index == "T":
        return lam([C], lambda c: c(left, d, lam([o], lambda x: c(right, K(x), d, d)), d))
    if index == "E":
        return lam([C], lambda c: c(left, K(c(right, I, d, d)), d, d))
    if index == "W":
        return lam([C], lambda c: c(const(2, b), d, d, K(c(left, d, d, I))))
    return lam([C], lambda c: c(left if index == "A" else right, d, d, d))


def inputs(index, b, g):
    d = K(b)
    gate = lam([S], lambda k: g(k) if index == "N" else k(b))

    def first(a):
        if index == "N":
            return a(const(2, b), K(a(right, I)))
        return a(right if index == "B" else left, d if index == "T" else I)

    def tail(x, u, t, f, r, s, v):
        if index == "N":
            return f(u(r(t)), x(b, s(b)))
        if index == "T":
            return f(g(s), x(r(b), b))
        if index == "E":
            return r(f(b, g(I)))
        if index == "W":
            return v(f(g(I), b))
        return g(lam([o], lambda w: f(x(w, b), b) if index == "A" else f(b, x(b, w))))

    return gate, lam([CZ], first), supply(index, b), lam([P, S, o, *ST], tail)


def mix(big, small, mode, m, star, y, parent, reference=None):
    """One binary f, all other slots unary. Optional replay in slots 0,3."""
    own = m(*small)
    other = star(*big)

    def arg(z, i, j):
        if i == j:
            if reference is None:
                return z
            return reference[0](z, parent) if i == 0 else reference[0](parent, z)
        if mode == "z":
            return own
        answers = (own, other) if i == 0 else (other, own)
        return y(lam(ST, lambda h, *r: m(const(2, h(*answers)), *r)))

    def binary(l, r):
        trial = big[0](small[0](arg(l, 0, 0), arg(l, 0, 1)),
                       small[0](arg(r, 1, 0), arg(r, 1, 1)))
        return small[0](trial, trial)

    def unary(k):
        def use(w):
            check = w if reference is None or k != 3 else reference[k](w)
            return small[k](big[k](check))
        return lam([o], use)

    return (lam([o, o], binary),) + tuple(unary(i) for i in range(1, len(big)))


def solution(form):
    types = [o, G, Z, Y, M]

    def answer(b, gate, z, y, m):
        def bind(t):
            def at_y(chosen, big):
                call = m(*chosen, t)
                if form == "given":
                    return y(call)
                star = m(big[0], I, b)

                def save(*stored):
                    def fresh(*new):
                        args = mix(stored, new, "y", call, star, y, y(call))
                        return call(*args)
                    if form != "replay":
                        return y(lam(ST, fresh))

                    def again(*other):
                        def inner(*new):
                            args = mix(other, new, "y", call, star, y,
                                       y(call), reference=stored)
                            return call(*args)
                        return y(lam(ST, inner))
                    return y(lam(ST, again))
                return y(lam(ST, save))

            if form == "given":
                return z(lam([P, S], lambda x, u: at_y((x, u), None)))

            def outer(*old):
                def inner(*new):
                    main = lam([P, S], lambda x, u: y(m(x, u, t)))
                    return at_y(mix(old, new, "z", main, main, z, z(main)), old)
                return z(lam([P, S], inner))
            return z(lam([P, S], outer))
        return gate(lam([o], bind))
    return lam(types, answer)


def typed():
    assert [order(ty) for ty in (G, Z, Y, M, J.ty)] == [3, 4, 4, 3, 4]
    n = 0
    for form in ("given", "placed", "replay"):
        term = solution(form)
        assert order(term.ty) == 5
        rows = [read(lambda b, g, _: term(b, *inputs(i, b, g)), 0) for i in MODES]
        for row in rows:
            check_row(row, True)
        assert normal(pack(rows)) == normal(J)
        n += len(rows)

    for actual, reference, use_star, good in (
        ("T", L, True, True), ("N", R, True, True),
        ("N", D, True, False), ("N", R, False, False)
    ):
        # Compare the two replies at the stated mismatch, not at the root.
        def run(b, g, p):
            dark = lam([S], lambda _: b)
            _, _, y, m = inputs(actual, b, dark)
            d, h = K(b), K(p)
            x, u, t = (left, d, b) if actual == "T" else (const(2, b), h, p)
            f = {D: const(2, b), L: left, R: right}[reference]
            saved = (right, h, d, d) if actual == "T" else (right, d, h, d)
            active = m(x, u, t)
            star = m(f, I, b) if use_star else active
            v = mix(saved, (left, d, d, d), "y", active, star, y, y(active))
            return active(*v)
        check_row(read(run, 1), good)
        n += 1
    return n

@lru_cache(None)
def walk(index, tree):
    """Trace tagged nodes using supplied projections and suspended calls."""
    def call(*variables):
        def step(t, path):
            if not isinstance(t, tuple):
                return (path,), t
            value = variables[t[0]]
            if value is None:  # T's s captures the argument of the current use.
                suffix, leaf = call(R, step(t[1], path+(1,)), D, D)
            elif isinstance(value, tuple):
                suffix, leaf = value
            elif value < L:
                suffix, leaf = (), value
            else:
                suffix, leaf = step(t[value-1], path+(value-1,))
            return (path,)+suffix, leaf
        return step(tree, ())

    if index == "N":
        return call(L, call(R, D, call(L, L, D, D), D), D, D)
    if index == "T":
        return call(L, D, None, D)
    if index == "E":
        return call(L, call(R, L, D, D), D, D)
    if index == "W":
        return call(D, D, D, call(L, D, D, L))
    return call(L if index == "A" else R, D, D, D)


def tags(index, tree):
    addrs = tuple(nodes(tree))

    def apply(b, p, *letters):
        mark = dict(zip(addrs, letters))

        def bind(*slots):
            def at_node(t, path):
                if isinstance(t, tuple):
                    parts = (at_node(a, path+(i,)) for i, a in enumerate(t[1:], 1))
                    result = slots[t[0]](*parts)
                else:
                    result = p if t == H else b
                return mark[path](result)
            return at_node(tree, ())
        return supply(index, b)(lam(ST, bind))

    t = normal(lam([o, o]+[S]*len(addrs), apply))[1]
    word = []
    while t[1]:
        word.append(addrs[t[0]-2])
        t, = t[1]
    return tuple(word), t[0]


def vector(tree, w, stop):
    v = [D]*len(AR)
    for i in w:
        v[tree[0]] = i+1
        tree = tree[i]
    if stop:
        v[tree[0]] = H
    return tuple(v)


def tests(tree, word):
    return {vector(tree, w, True) for w in word[:-1]} | {vector(tree, word[-1], False)}


def extend(index, a):
    if index != "W" and a[0] == D:
        return ((L,)+a[1:], (R,)+a[1:])
    return (a,)


def through(word, way, k):
    return word[:word.index(way[:k])+1]


def rating(tree, way, a, replays):
    for i in way:
        if tree[0] in replays:
            entry = a[tree[0]]
            if entry == D:
                return False
            if entry != i+1:
                return True
        tree = tree[i]
    return True


@lru_cache(None)
def mask(v):
    return sum(1 << j for j, tree in enumerate(trees(AR)) if at(tree, v))


@lru_cache(None)
def misses(index):
    return sum(1 << j for j, tree in enumerate(trees(AR)) if not walk(index, tree)[1])


def paths():
    stats = Counter()
    for index, tree in product(MODES, trees(AR)):
        assert tags(index, tree) == walk(index, tree)
        stats["typed traces"] += 1
        word, hit = walk(index, tree)
        way = spine(word)
        if hit:
            stats["successes"] += 1
        if index == "W":
            k0 = len(way)
            assert all(w == way[:len(w)] for w in word)
        else:
            k0 = 0
            t = tree
            for k, choice in enumerate(way, 1):
                assert t[0] != 3
                if t[0] == 0:
                    k0 = k
                t = t[choice]
            assert all(w == way[:len(w)] for w in through(word, way, k0))
        for k in range(k0, len(way)+1):
            sample = through(word, way, k)
            if k > k0 and any(w != way[:len(w)] for w in sample):
                stats["delayed"] += 1
            bad = misses(index)
            for a in tests(tree, sample):
                if not rating(tree, way, a, {0, 3}):
                    stats["without padding"] += 1
                for v in extend(index, a):
                    assert rating(tree, way, v, {0, 3})
                    stats["replay entries"] += 1
                    bad &= mask(v)
            assert not bad
            stats["sufficient lists"] += 1
    return stats

def compare(oref, saved, fresh, tree, star):
    # On N after the first child of f, a second reading can use the other
    # arm. The current comparison can replay f, but must leave r alone.
    a, h = saved[0], fresh[0]
    if h < L:
        return h
    if a < L:
        return a
    if h != a:
        return at(tree, fresh) if a == L else at(star, saved)
    assert a == L
    if oref[0] != L:
        return H if oref[0] != D else D
    values = [a]
    for i in range(1, 4):
        current = fresh[i] if fresh[i] < L else saved[i]
        if current == L and i == 3:
            current = oref[i]
        values.append(current)
    return at(tree, values)


def payments():
    # Model the three realizable cases of the earlier choice (section 7).
    common = (0, (1, D), (2, D))
    short = (0, H, D)
    long = (0, (1, H), (2, D))
    word, _ = walk("N", common)
    way = spine(word)
    assert way == (1, 1)
    saves = {k: tests(common, through(word, way, k)) for k in (1, 2)}
    records = (("cut", short, 1, (0, (1, D), D)),
               ("paid cut", short, 2, common), ("full", long, 2, common))
    stats = Counter()
    for earlier, current in product(records, repeat=2):
        name, tree, k, star = current
        now, goal = walk("N", tree)
        assert goal == H
        for prior, a in product(saves[earlier[2]], saves[k]):
            fresh = tests(tree, through(now, way, 1) if a[0] == R else now)
            for test in fresh:
                assert compare(prior, a, test, tree, star) == H
                stats["pairs"] += 1
                if a[0] == test[0] == L and prior[0] == R:
                    stats["replay disagreement"] += 1
                if name == "paid cut" and a[0] == R and test[0] == L:
                    assert at(tree, a) == D and at(star, a) == H
                    stats["needs the other term"] += 1
    # Neither always taking the longest list nor always taking the first
    # length implements this comparison.
    off = (R, D, H, D)
    arm = (L, D, D, D)
    further = (L, L, D, D)
    assert off in saves[2] and off not in saves[1]
    assert compare(arm, off, arm, short, records[0][3]) == D
    assert compare(arm, arm, further, long, common) == D
    return stats


def limit():
    # Nonliteral at the unary stop, so giving f a projection on that stop
    # would be unsound. The same unary is delayed on N.
    t = (1, (0, H, D))
    cut = (0, H, H)
    assert at(cut, (D, H, D, D)) == D
    assert all(at(cut, (u, D, D, D)) == H for u in (L, R, H))

    def bad(b, g, p):
        return lam([C], lambda c: c(const(2, b), K(c(left, I, K(b), K(b))), K(b), K(b)))(
            lam(ST, lambda f, r, s, v: f(p, p)))

    check_row(read(bad, 1), False)
    assert at(t, (D, H, D, D)) == H
    assert not rating(t, (1, 1), (D, H, D, D), {0})
    common = (0, (1, D), (2, D))
    word, _ = walk("N", common)
    old = tests(common, through(word, (1, 1), 1))
    example = (0, (1, H), D)
    assert walk("N", example)[1] == D
    for a in old:
        for v in product(range(4), range(3), range(3), range(3)):
            if all(x == D or x == y for x, y in zip(a, v)):
                if rating(common, (1, 1), v, {0, 1}):
                    assert at(example, v) == H


if __name__ == "__main__":
    print("typed rows", typed(), "products", 3)
    print(dict(paths()))
    print(dict(payments()))
    limit()
    print("failed comparison controls OK")
