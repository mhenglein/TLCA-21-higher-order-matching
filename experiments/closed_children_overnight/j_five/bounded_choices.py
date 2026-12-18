"""Typed controls for bounded_choices.md. No unbounded search."""
from itertools import product, permutations

from choice_words import paired
from first_child import N, TYPES, C, Y
from replay import lam, arrow, normal, order, pack, G, I, J, K, o, S
from rows import left, right
from branch_sites import L, R

OPTIONS = ((L, R), (L, R), (L,))
SLOTS = {L: left, R: right}
B4 = arrow(o, o, o, o, o)
F = arrow(B4, o)


def supply(ij, nest):
    a, b = map(SLOTS.get, ij)

    def body(c):
        trans = lam([o], lambda x: c(a, b, K(x))) if nest else I
        return c(a, b, trans)
    return lam([C], body)


def source(ij, g, miss=False):
    n = 2 * (ij[0] - L) + (ij[1] - L)
    return lam([B4], lambda k: g(lam([o], lambda v: k(*(
        v if i == n and not miss else g(I) for i in range(4))))))


def answer(short=False):
    def body(y, a):
        def main(f, r, u):
            def pick(i, j, k, l):
                return f(i, k) if short else f(r(i, j), r(k, l))
            return u(a(lam([o]*4, pick)))
        return y(lam(TYPES, main))
    return lam([Y, F], body)


def test_body():
    x = answer()
    assert [order(t) for t in (C, Y, F, x.ty, J.ty)] == [3, 4, 3, 5, 4]
    for short in (False, True):
        candidate = answer(short)
        count = 0
        rows = []
        for nest, i, j in product((False, True), (L, R), (L, R)):
            closed = lam([G], lambda g: candidate(supply((i, j), nest), source((i, j), g)))
            hit = normal(closed) == normal(J)
            assert hit == ((not short) or j == L)
            count += int(hit)
            rows.append(lam([o, G], lambda _, g: candidate(supply((i, j), nest), source((i, j), g))))
        assert (normal(pack(rows)) == normal(J)) == (not short)
        if not short:
            rows[0] = lam([o, G], lambda _, g: candidate(supply((L, L), False), source((L, L), g, True)))
            assert normal(pack(rows)) != normal(J)
        print("shortcut" if short else "answer", count, "of 8")


def side(ij, nest, choices, word):
    def body(b, p, z):
        y = supply(ij, nest)

        def main(*xs):
            v = z
            for i in reversed(word):
                v = xs[i](*(v if j+L == choices[i] else b for j in range(N[i])))
            return v
        return paired(y, lam(TYPES, main), lam(TYPES, lambda *_: p), b, choices)
    return normal(lam([o]*3, body))[1]


def no_side():
    n = hits = 0
    for length in range(4):
        for word in permutations(range(3), length):
            for nest, ij, choices in product((False, True), product((L, R), repeat=2), product(*OPTIONS)):
                result = side(ij, nest, choices, word)
                assert result in ((0, ()), (2, ()))
                hits += int(result == (2, ()))
                n += 1
    print(n, "open outer probes,", hits, "passes, no side use")


def crossing():
    def read(b, z, a0, a1, a2, a3, w, track, cut):
        def controller(c):
            change = lam([o, o], lambda x, _: c(right, right, K(x)))
            return c(left, change, K(b))
        y = lam([C], controller)
        def main(f, r, t):
            j = a1 if track == 0 else a2
            return a0(f(j(z if cut else r(a3(z), b)), b))
        return paired(y, lam(TYPES, main), lam(TYPES, lambda *_: w(b)), b, (L, L, L))
    for t in (0, 1):
        for cut in (True, False):
            term = lam([o, o, S, S, S, S, S], lambda *xs: read(*xs, t, cut))
            heads = []
            h, args = normal(term)[1]
            while args:
                heads.append(h)
                assert len(args) == 1
                h, args = args[0]
            if cut:
                assert heads == [2, 3+t] and h == 1, (heads, h)
            else:
                assert heads == [2, 3+t, 2, 6] and h == 0, (heads, h)
    print("two passes and two different placements emitting the same site")


if __name__ == "__main__":
    test_body()
    no_side()
    crossing()
