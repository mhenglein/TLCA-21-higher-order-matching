"""Bounded controls for link_deadlines.md. Python 3.9+, local typed checker."""
from itertools import product

from branch_sites import D, H, L, R, at, trees
from ordered_events import game, grid
from replay import I, K, S, arrow, lam, o, order
from rows import C, P, left, read, right
from support import check_row

E = arrow(S, S, o)
Y, Z, W = arrow(C, o), arrow(E, S, o), arrow(C, P, o)
F = arrow(S, P, o)


def parameters(i, b, g, p, extra):
    d, d2 = K(b), K(K(b))

    def y(c):
        if i == 0:
            return c(left, I)
        if i == 1:
            return c(right, d)
        if i == 2:
            return c(d2, K(c(left, I)))
        return c(K(K(c(left, I))), d)

    def z(e, a):
        if i == 0:
            return e(a, I)
        if i == 1:
            return e(I, d)
        if i == 2:
            return e(a, d)
        return e(d, K(e(a, I)))

    def w(c, a):
        f = lam([o, o], lambda l, r: a(l, b))
        if i == 0:
            return c(f, I)
        if i == 1:
            return c(lam([o, o], lambda l, r: a(b, r)), d)
        if i == 2:
            return c(f, d)
        return c(d2, K(c(f, I)))

    def final(h, x):
        if i == 0:
            return g(lam([o], lambda v: h(x(v, b))))
        if i == 1:
            return g(lam([o], lambda v: x(b, v)))
        if i == 2:
            return x(p, b)
        return h(x(p, b))
    ys = [lam([C], y), lam([E, S], z)]
    if extra:
        ys.append(lam([C, P], w))
    return ys + [lam([S, P], final), b]


def witness(seq, hseq, link, extra):
    def body(y, z, *args):
        final, b = args[-2:]

        def use(x, u):
            def pair(zeta, k):
                def call(f, v):
                    def wrap(word, a):
                        for key in reversed(word):
                            if key == 'x':
                                a = x(a, a)
                            elif key == 'f':
                                a = f(a, a)
                            else:
                                a = dict(z=zeta, u=u, k=k, v=v)[key](a)
                        return a

                    first = lam([o], lambda l: wrap(hseq, l))
                    second = lam([o, o], lambda l, r:
                                 wrap(seq, f(l, r) if extra else x(l, r)))
                    return final(first, second)

                if extra:
                    return args[0](lam([P, S], call), x)
                return call(x, I)

            return z(lam([S, S], pair), [u, I, K(b)][link])
        return y(lam([P, S], use))
    types = [Y, Z] + ([W] if extra else []) + [F, o]
    return lam(types, body)


def ok(i, seq, hseq, link, extra):
    # Independent prediction by applying the slot values. The symbol f at B
    # goes right, so the common diagonal always transmits on that row.
    def final(x, u, zeta, k, f, v):
        def wrap(word, a):
            for s in reversed(word):
                if s in 'xf':
                    q = x if s == 'x' else f
                    if q < L:
                        a = q
                else:
                    q = dict(z=zeta, u=u, k=k, v=v)[s]
                    if q < L:
                        a = q
            return a
        q = f if extra else x
        visible = (q == R) if i == 1 else (q == L)
        out = wrap(seq, q if q < L else int(visible))
        return wrap(hseq, out) if i in (0, 3) else out

    def yz(x, u):
        def zw(zeta, k):
            if not extra:
                return final(x, u, zeta, k, x, L)

            def w(f, v):
                return final(x, u, zeta, k, f, v)
            a = x if x < L else (x if x == (R if i == 1 else L) else D)
            if i == 0:
                return w(a, L)
            if i in (1, 2):
                return w(a, D)
            return w(D, w(a, L))

        a = [u, L, D][link]
        if i == 0:
            return zw(a, L)
        if i == 1:
            return zw(L, D)
        if i == 2:
            return zw(a, D)
        return zw(D, zw(a, L))

    return (yz(L, L), yz(R, D), yz(D, yz(L, L)), yz(yz(L, L), D))[i]


def typed():
    assert [order(t) for t in [Y, Z, W, F]] == [4, 4, 4, 3]
    count = wins = 0
    for extra in [False, True]:
        seqs = ["", "z", "u", "zx", "xz", "k", "uz", "zu", "zzx"]
        first = ["", "x", "k", "kx", "xk", "ukx"]
        if extra:
            first = ["vxk", "vkx", "xvk", "kx", "vx", "kv"]
        for seq, hseq, link in product(seqs, first, range(3)):
            a = witness(seq, hseq, link, extra)
            assert order(a.ty) == 5
            hit = True
            for i in range(4):
                answer = bool(ok(i, seq, hseq, link, extra))
                row = read(lambda *vs: a(*parameters(i, *vs, extra)), int(i >= 2))
                check_row(row, answer)
                hit &= answer
                count += 1
            if (seq, hseq, link) == ("zx" if extra else "z", "vkx" if extra else "kx", 0):
                assert hit
            wins += hit
    assert (count, wins) == (1296, 15)
    return count, wins

def cmps():
    count = hits = 0
    for kind in 'YZW':
        ar = (1, 1) if kind == 'Z' else (2, 1)
        links = [D] if kind == 'Y' else range(3 if kind == 'Z' else 4)
        for c, d, t in product(trees(ar), links, (0, 1)):
            def call(x, u):
                return at(c, (x, u))
            if kind == 'Y':
                more = call(L, L)
                ans = call(D, more) if t == 0 else call(more, D)
            elif kind == 'Z':
                more = call(d, L)
                ans = call(d, D) if t == 0 else call(D, more)
            else:
                more = call(H if d == R else d, L)
                e = D if d == R else d
                ans = call(e, D) if t == 0 else call(D, call(e, L))
            assert not ans or more
            if t == (0 if kind == 'Y' else 1):
                assert not ans or call(D, H)
            hits += ans
            count += 1
    assert (count, hits) == (300, 68)
    return count, hits


def order_test():
    # Time, N at X and A at h. Z opens at z, Y uses it at u before x.
    # W needs x before the mark f on X. The terminal may use f.
    sizes = ((0, 0, 0), (1, 1, 1), (1, 2, 1), (1, 1, 1))
    zy = (1, ((0, 0, -1, 0), (1, 0, -1, 0)))
    yw = (2, ((0, 0, 1, 0), (1, 0, -1, 1)))
    for broken in (False, True):
        # If the only possible source were W itself, the inequalities
        # would require f < u < x < f across successive requests.
        source = (3, zy[1]) if broken else zy
        requests = [[((3, ()),)], [], [(source,)], [(yw,)]]
        assert game(sizes, requests)[0] == (not broken)
        assert grid(sizes, requests, 4) == (not broken)
    return 2


def word(guards, seq):
    return next((guards[i] for i in seq if guards[i] != L), H)


def substitution():
    # Actual Z and W operations. Read the old a,b guards in the continuation,
    # allow repeated uses of either slot, and replace the link guard by a word on a,b.
    count = passed = active = 0
    for n in range(5):
        for seq, t in product(product("zkab", repeat=n), (0, 1)):
            count += 1
            current = tuple(s for s in dict.fromkeys(seq) if s in "zk")
            if current and (current[0] != "zk"[t] or (not t and "k" in current)):
                continue
            passed += 1
            for a, b, part in product((D, H, L), (D, H, L), ("", "a", "ab", "ba")):
                g = dict(a=a, b=b)
                for kind in ("Z", "W"):
                    def call(z, k):
                        return word(dict(g, z=z, k=k), seq)
                    # At W, the binary link chooses left with this guard.
                    d = D if 'z' not in seq else next((g[s] for s in part if g[s] != L), L)
                    out = call(d, D) if t == 0 else call(D, call(d, L))
                    assert out == word(g, "".join(seq).replace("k", "").replace("z", part))
                    active += 'z' in seq
    assert (count, passed, active) == (682, 307, 11160)
    return count, passed, active


if __name__ == "__main__":
    print("typed rows and passing terms", typed())
    print("inside argument pairs and hits", cmps())
    print("ordered systems", order_test())
    print("words, passing, active checks", substitution())
