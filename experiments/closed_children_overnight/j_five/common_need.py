"""Typed controls and finite comparisons for common_need.md. Python 3.9+."""
from collections import Counter
from itertools import product

from replay import I, K, S, arrow, lam, normal, o, order
from rows import C, P, Y, left, read, right
from siblings import D, H, L, R, WIDTHS, branch, get, paths, probe, table
from rows import at
from support import check_row


def examples():
    yt, et = arrow(C, P, o), arrow(P, S, S, o)
    assert [order(t) for t in (Y, yt, et)] == [4, 4, 3]

    def term(mode):
        def body(w, y, e, b):
            def outer(x, s):
                def active(f, u):
                    if mode == 'old':
                        return e(f, s, u)

                    def new(l, r):
                        # O selects by the prior x. The negative control
                        # tries to use the global query instead.
                        a = e(f, s, u)
                        v, h = f(l, a), f(a, r)
                        z = x(v, h) if mode == 'keep' else w(lam([P, S], lambda k, t: t(k(v, h))))
                        return lam([o], lambda arg: f(arg, arg))(z)
                    return e(lam([o, o], new), s, u)
                return y(lam([P, S], active), x)
            return w(lam([P, S], outer))
        ans = lam([Y, yt, et, o], body)
        assert order(ans.ty) == 5
        return ans

    def test(i, b, g, p):
        m = K(K(b))

        def w(c):
            return (c(left, I), c(m, K(c(right, I))), c(left, K(b)), c(m, I))[i]

        def y(c, d):
            return (c(d, I), c(m, K(c(d, I))), c(d, K(b)), c(m, I))[i]

        def e(f, s, u):
            return (g(lam([o], lambda z: f(s(u(z)), b))),
                    s(u(g(lam([o], lambda z: f(b, z))))), f(p, b), p)[i]
        return lam([C], w), lam([C, P], y), lam([P, S, S], e), b

    for mode, i in product(['old', 'fixed', 'keep'], range(4)):
        body = term(mode)
        check_row(read(lambda *xs: body(*test(i, *xs)), int(i >= 2)),
                  mode != 'fixed' or i != 2)

    for use, long in product([True, False], repeat=2):
        def q(b, z, p):
            d = I if use else K(b)
            return lam([C, S], lambda c, s: c(left, s))(
                lam([P, S], lambda f, u: f(u(z) if long else z, p)), d)
        assert normal(lam([o]*3, q)) == normal(lam([o]*3, lambda b, z, p: z if use or not long else b))
    print("four inputs, older choice and later unary failure passed")


def clauses(variants):
    def obs(y, path, end):
        return get(y, branch(path, end, WIDTHS, H))

    def named(y, path):
        return obs(y, path, D) != obs(y, path, H)

    if any(not obs(y, (), H) for y in variants):
        return "empty"
    for path in paths():
        if not any(named(y, path) for y in variants):
            continue
        if 0 not in dict(path):
            if not all(obs(y, path, H) for y in variants):
                return "unary"
        else:
            k = next(i for i, (slot, _) in enumerate(path) if slot == 0)
            start, arm = path[:k], path[k][1]
            for y in variants:
                if probe(y, start, 0) == arm and not obs(y, path, H):
                    return "extension"
    return "pass"


def direct():
    # c supplied with d : P and r : S. Varying only d must pass.
    facts = {(d, r): table(lambda t: t & at(d, r)) for d in (D, H, L, R)
             for r in (D, H, L)}
    for r in (D, H, L):
        assert clauses({facts[d, r] for d in (D, H, L, R)}) == "pass"
    # Changing only the suffix in the control of section 6 loses
    # a longer path even with the very same first probe.
    y, z = facts[L, L], facts[L, D]
    end = ((0, L), (1, L))
    assert probe(y, (), 0) == probe(z, (), 0) == L
    assert get(y, branch(end, H, WIDTHS, H)) and not get(z, branch(end, H, WIDTHS, H))
    pairs = Counter(clauses({a, b}) for a, b in product(facts.values(), repeat=2))
    assert pairs == {"pass": 112, "unary": 28, "extension": 4}
    print("two partial supplies", dict(pairs))


def readings():
    # One fresh callback lambda f u. f (u z) p. In the sibling expression
    # for its binary argument insert tags x and h around the chosen branch.
    # Track a fresh name and an actual cut to b or p, using values
    # 0, 1 and 2 (the first fresh name).
    def send(w, x, h, z):
        for k in reversed(w):
            v = (x, h)[k]
            if v != L:
                z = v
        return z

    def run(a, c, x, h, long):
        # Y c s = c (lambda l r. a l) (lambda z. c' z).
        return send(a, x, h, send(c, x, h, 2) if long else 2)

    ws = [w for n in range(4) for w in product(range(2), repeat=n)]
    hist = Counter()
    for a, c in product(ws, repeat=2):
        assert run(a, c, L, L, True) == 2
        ok = all(run(a, c, x, h, False) != 2 or run(a, c, x, h, True) != D
                 for x, h in product(range(3), repeat=2))
        assert ok == (set(c) <= set(a))
        hist[ok] += 1
        for x, h in product(range(3), repeat=2):
            if run(a, c, x, h, False) == 2:
                assert all((x, h)[k] == L for k in a)
                if ok:
                    assert run(a, c, x, h, True) == 2
    assert hist == {True: 145, False: 80}
    print("full and first probes with repeated older tags", dict(hist))


def compare():
    # Compare the computed action on arbitrary ground arguments,
    # including arms which are neither of the two before directions.
    n = 0
    for k in range(2, 6):
        arms = tuple(range(k))
        for i, j in product(arms, repeat=2):
            if i == j:
                continue
            for u, a, z in product((i, j, None), arms, product(range(2), repeat=k)):
                v = [z[h] if h == a else 1 for h in arms]
                out = 1 if u is None else v[u]
                assert out >= z[a] and out == (z[a] if a == u else 1)
                n += 1
    assert n == 12384
    print("fresh projection comparisons", n)


if __name__ == '__main__':
    examples()
    direct()
    readings()
    compare()
