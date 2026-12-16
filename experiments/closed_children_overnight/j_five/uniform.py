"""Typed controls for uniform.md, Python 3.9+, no third-party packages."""
from itertools import product

from permutations import check_long
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, left, read, right
from support import check_row


def args(t):
    while t != o:
        yield t[0]
        t = t[1]


def arity(t):
    fields = tuple(args(t))
    assert all(x == o for x in fields)
    return len(fields)


def bits(n):
    assert n >= 0
    return max(0, n-1).bit_length()


def places(s):
    return max(1, bits(s))


def digits(i, d):
    assert 0 <= i < 2**d
    return tuple((i >> k) & 1 for k in reversed(range(d)))


def const(z):
    return K(K(z))


def mux(q, leaves, b, j=0):
    if not q:
        return leaves[j] if j < len(leaves) else b
    return q[0](mux(q[1:], leaves, b, 2*j), mux(q[1:], leaves, b, 2*j+1))


def encode(f):
    s = arity(f.ty)
    d = places(s)
    def make(j):
        return lam([o, o], lambda *lr: f(*(lr[digits(i, d)[j]] for i in range(s))))
    return tuple(make(j) for j in range(d))


def decode(q, s, b):
    assert len(q) == places(s)
    return lam([o]*s, lambda *xs: mux(q, xs, b))


def unpack(q, ty, b):
    i = 0
    for f in args(ty):
        s = arity(f)
        n = places(s)
        yield decode(q[i:i+n], s, b)
        i += n


def types(ts):
    w = len(ts)
    for t in ts:
        cs = tuple(args(t))
        for c in cs:
            w = max(w, bits(len(cs))+sum(places(arity(f)) for f in args(c)))
    m = w+1
    cm = arrow(*([P]*m), o)
    um = arrow(cm, o)
    return m, cm, um


def supply(ts, ys, b):
    m, cm, um = types(ts)
    assert tuple(y.ty for y in ys) == ts
    def call(c):
        def msg(mode, fields):
            assert len(fields) <= m-1
            return c(mode, *fields, *([const(b)]*(m-1-len(fields))))

        def payload(ty, j, count):
            tag = tuple((left, right)[v] for v in digits(j, bits(count)))
            def send(*fs):
                return msg(right, tag + tuple(h for f in fs for h in encode(f)))
            return lam(tuple(args(ty)), send)

        def field(y):
            cs = tuple(args(y.ty))
            return const(y(*(payload(ty, j, len(cs)) for j, ty in enumerate(cs))))
        return msg(left, tuple(map(field, ys)))
    y = lam([cm], call)
    assert y.ty == um
    return y


def recover(y, i, ty, b):
    cs = tuple(args(ty))
    n = bits(len(cs))
    def body(*vs):
        def get(mode, *zs):
            vals = [v(*unpack(zs[n:], t, b)) for v, t in zip(vs, cs)]
            return mode(zs[i](b, b), mux(zs[:n], vals, b))
        return y(lam(tuple(args(y.ty[0])), get))
    result = lam(cs, body)
    assert result.ty == ty
    return result


def prefix(m, d, tree):
    um = arrow(arrow(*([P]*m), o), o)
    def body(y, b):
        def go(fs):
            if len(fs) == d:
                return tree(fs, b)
            return y(lam([P]*m, lambda *block: go(fs+(block,))))
        return go(())
    ans = lam([um, o], body)
    check_long(ans)
    assert order(ans.ty) == 5
    assert [order(t) for t in (P, um[0], um, J.ty)] == [2, 3, 4, 4]
    return ans


def pull(m, term):
    """Quote a closed candidate λY b.M. Levels 0 and 1 denote Y and b."""
    ty, node = normal(term)
    def collect(n, depth):
        head, children = n
        if head == 1:
            assert not children
            return depth, lambda fs, b: b
        if head == 0:
            cb, = children
            return collect(cb, depth+1)
        i, j = divmod(head-2, m)
        assert 0 <= i < depth
        (a, u), (c, v) = (collect(x, depth) for x in children)
        return max(a, c), lambda fs, b: fs[i][j](u(fs, b), v(fs, b))
    d, tree = collect(node, 0)
    t = prefix(m, d, tree)
    assert t.ty == ty
    return t, d


def slot_tests():
    count = 0
    for s in range(8):
        for level in (0, 1):
            for mode in range(-2, s):
                for case in range(-1, s):
                    def goal(b, g, p):
                        hit = p if level else g(I)
                        def body(*xs):
                            if mode >= 0:
                                return xs[mode]
                            return hit if mode == -1 else b
                        f = lam([o]*s, body)
                        return decode(encode(f), s, b)(
                            *(hit if case == j else b for j in range(s)))
                    ok = mode == -1 or (mode >= 0 and case == mode)
                    check_row(read(goal, level), ok)
                    count += 1
        if s == 3:
            t = arrow(*([o]*s), o)
            assert normal(lam([t, o], lambda f, b: decode(encode(f), s, b))) != (
                normal(lam([t, o], lambda f, b: f)))
    print("digit tests", count)


def mixed_tests():
    # Four global heads. A ground name, a unary, a third-order observer
    # and a fourth-order head with three different argument types.
    ternary = arrow(o, o, o, o)
    c = arrow(ternary, S, o, o)
    top = arrow(c, o, arrow(P, S, o), o)
    ts = (o, S, G, top)
    m, cm, um = types(ts)
    assert m == 7
    def old(x, e, obs, y):
        def first(f, v, z):
            # Both z and the local t can be returned through a callback.
            return obs(lam([o], lambda t: f(v(t), e(z), x)))
        def third(f, v):
            return f(obs(v), e(y(lam([ternary, S, o], lambda u, h, a: a),
                                  x, lam([P, S], lambda u, h: h(x)))))
        return y(lam([ternary, S, o], first), x, lam([P, S], third))

    def encoded(y, b):
        return old(*(recover(y, i, t, b) for i, t in enumerate(ts)))
    original = lam(ts, old)
    before = lam([um, o], encoded)
    after, d = pull(m, before)
    assert d >= 3 and order(original.ty) == 5
    count = ok_count = 0
    for level, branch, u, v, a in product(range(2), range(3), range(5), range(3), range(2)):
        def values(b, g, p):
            hit = p if level else g(I)
            x = hit if a else b
            e = [K(b), K(hit), I][v]
            obs = g if not level else lam([S], lambda h: h(p))
            tri = lam([o]*3, lambda *xs: (xs+(b, hit))[u])
            def supply_top(k, w, l):
                if branch == 0:
                    return k(tri, e, x)
                if branch == 1:
                    return w
                return l((left, right, const(x), const(hit), const(b))[u], e)
            return x, e, obs, lam([c, o, arrow(P, S, o)], supply_top)
        def row(term):
            def body(b, g, p):
                ys = values(b, g, p)
                if term is original:
                    return term(*ys)
                return term(supply(ts, ys, b), b)
            return read(body, level)
        rows = [row(t) for t in (original, before, after)]
        expected = normal(rows[0]) == normal(read(lambda b, g, p: g(I), 0))
        for test in rows:
            check_row(test, expected)
        count += 1
        ok_count += int(expected)
    assert 0 < ok_count < count

    # A true shift. In the body under g, a before hit at x cannot supply t.
    # Check that actual payloads under c are not captured. The ternary slot
    # is either a projection or a g head whose answer depends on using t.
    def body(y, b):
        y0 = recover(y, 0, top, b)
        return y0(lam([ternary, S, o], lambda f, h, x: f(x, h(x), b)),
                  b, lam([P, S], lambda f, h: b))
    m0, _, u0 = types((top,))
    candidate, _ = pull(m0, lam([u0, o], body))
    for a, i in product(range(2), range(4)):
        def goal(b, g, p):
            def apply(k, w, l):
                def inner(x):
                    f = lam([o]*3, lambda *xs: (xs+(g(I),))[i])
                    return k(f, K(g(I)), g(I) if a else x)
                return g(lam([o], inner))
            h = lam([c, o, arrow(P, S, o)], apply)
            return candidate(supply((top,), (h,), b), b)
        check_row(read(goal, 0), not a and i == 0)
    print("mixed triples", count, "positive", ok_count, "layers", d, "shift tests", 8)


def balanced(k, word, d):
    assert len(word) < 2**d
    def emit(fs, b):
        def fill(blocks, w, end):
            if not w:
                return end
            mode, *zs = blocks[0]
            j = len(w)//2
            return mode(fill(blocks[1:], w[:j], zs[w[j]](b, b)),
                        fill(blocks[1:], w[j+1:], end))
        return fill(fs, word, b)
    return prefix(k+1, d, emit)


def word_tests():
    count = packed = 0
    for k in range(1, 16):
        ts = (S,)*k
        word = tuple(range(k))
        d = bits(k+1)
        assert 2**(d-1) <= k < 2**d

        def test(w, h):
            nonlocal count, packed
            z = balanced(k, w, h)
            def result(b, *es):
                return z(supply(ts, es, b), b)

            def expected(b, *es):
                ans = b
                for j in reversed(w):
                    ans = es[j](ans)
                return ans
            assert normal(lam((o,)+ts, result)) == normal(lam((o,)+ts, expected))
            rows = []
            hits = []
            for i in range(k):
                def goal(b, g, p):
                    return result(b, *(I if j < i else K(g(I) if i == j else b)
                                       for j in range(k)))
                ok = next((j for j in w if j >= i), None) == i
                row = read(goal, 0)
                check_row(row, ok)
                rows.append(row)
                hits.append(ok)
                count += 1
            if k <= 6:
                assert (normal(pack(rows)) == normal(J)) == all(hits)
                packed += 1
            return all(hits)
        assert test(word, d)
        assert not test(word[:2**(d-1)-1], d-1)
        if k >= 2:
            assert not test(tuple(reversed(word)), d)
    print("unary word tests", count, "packed", packed)


def directions(rows, n):
    for sigma in product("*LR", repeat=n):
        group = [r for r in rows if all(q == "*" or x == q for q, x in zip(sigma, r))]
        if group and all(q != "*" or any(r[i] == "D" for r in group)
                         for i, q in enumerate(sigma)):
            return False
    return True


def close(rows, n):
    # All truth vectors of terminal trees on this exact list.
    table = {0}
    def mask(i, x):
        return sum(1 << k for k, row in enumerate(rows) if row[i] == x)
    fields = [tuple(mask(i, x) for x in "HLR") for i in range(n)]
    while True:
        prev = tuple(table)
        for h, l, r in fields:
            table.update(h | (u & l) | (v & r) for u in prev for v in prev)
        if len(prev) == len(table):
            return (1 << len(rows))-1 in table


def terminal_tests():
    from itertools import combinations
    count = hits = 0
    for n in range(4):
        words = [w for w in product("DHLR", repeat=n) if n <= 2 or w.count("H") == 1]
        for size in range(4):
            for rows in combinations(words, size):
                expected = close(rows, n)
                assert directions(rows, n) == expected
                count += 1
                hits += int(expected)
    print("terminal groups", count, "positive", hits)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    slot_tests()
    mixed_tests()
    word_tests()
    terminal_tests()
