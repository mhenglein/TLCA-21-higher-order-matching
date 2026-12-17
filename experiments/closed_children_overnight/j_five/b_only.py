"""Controls for b_only.md. Python 3.9+, the standard library and local checks."""
from itertools import product

from branch_sites import D, H, L, at, trees
from replay import I, K, S, arrow, lam, o, order
from rows import read
from support import check_row


C = arrow(S, S, o)
INTERNAL, LINK, FAIL = range(3)
VALUES = (D, H, L)
FIRST = ((), (0,), (1,), (0, 1), (1, 0))


def give(mode, i, b, g, p):
    def call(c, *args):
        link = args[0] if args else None
        d = K(b)
        supplied = K(p) if link is None else link
        if i == 0:
            return c(supplied, I)
        if i == 1:
            return c(I, d)
        if i == 2:
            return c(I if mode == FAIL else supplied, d)
        return c(d, K(c(supplied, I)))

    def final(a, h):
        if i < 2:
            return g(lam([o], lambda v: (a if i == 0 else h)(v)))
        return h(b) if i == 2 else a(h(b))

    y = lam([C, S] if mode == LINK else [C], call)
    z = g(K(b)) if i < 2 else p
    return y, lam([S, S], final), z, b


def witness(mode, repeat):
    def body(y, final, z, b):
        def step(f, k):
            def act(v):
                for _ in range(repeat):
                    v = f(v)
                return v
            return final(k, lam([o], act))
        main = lam([S, S], step)
        return y(main, K(z)) if mode == LINK else y(main)
    yt = arrow(C, S, o) if mode == LINK else arrow(C, o)
    term = lam([yt, C, o, o], body)
    assert [order(t) for t in [yt, C, o, term.ty]] == [4, 3, 1, 5]
    return term


def typed():
    tests = passes = 0
    for mode, repeat, i in product(range(3), range(1, 9), range(4)):
        term = witness(mode, repeat)
        row = read(lambda *args: term(*give(mode, i, *args)), int(i >= 2))
        ok = mode != FAIL or i != 2
        check_row(row, ok)
        tests += 1
        passes += ok
    assert (tests, passes) == (96, 88)
    return tests, passes


def supply(mode, t, c, d):
    u = d if mode == LINK else H
    if not t:
        return at(c, (L if mode == FAIL else u, D))
    return at(c, (D, at(c, (u, L))))


def guides(mode):
    return VALUES if mode == LINK else (H,)


def as_tree(word, end):
    for letter in reversed(word):
        end = letter, end
    return end


def test_calls():
    count = endpoints = 0
    failures = []
    for mode in range(3):
        for t, d in product(range(2), guides(mode)):
            for c in trees((1, 1)):
                low = supply(mode, t, c, d)
                assert not low or at(c, (d, L))
                if t:
                    assert not low or at(c, (D, H))
                count += 1
            if d != H:
                continue
            for seq in [(0,), (1, 0)]:
                large, small = (as_tree(seq, v) for v in [H, D])
                endpoints += 1
                if supply(mode, t, large, d) and not supply(mode, t, small, d):
                    failures.append((mode, t, seq))
    assert failures == [(FAIL, 0, (0,))]
    assert (count, endpoints) == (100, 12)
    return count, endpoints, failures


# Old guards 2,3 may occur anywhere. Guard 4 is over the one link node.
def operate(u, v):
    return v if u == L else u


def substitute(w, keep, end, vals):
    for x in reversed(w):
        if keep(x):
            end = operate(vals[x], end)
        else:
            end = x, end
    return end


def reduced(word, d):
    seq = []
    for s in word:
        if s >= 2 or s in seq:
            continue
        seq.append(s)
        if s == 0 and d != L:
            break
    assert tuple(seq) in FIRST
    return tuple(seq)


def guard_tests():
    count = short = links = 0
    for mode in range(3):
        for t, d in product(range(2), guides(mode)):
            for n in range(5):
                for w in product(range(4), repeat=n):
                    seq = reduced(w, d)
                    uses = 0 in seq
                    if uses and d == D:
                        continue
                    cuts = uses and d == H
                    endpoint = D if cuts else H
                    bound = w.index(0)+1 if cuts else len(w)
                    active = mode == LINK and uses
                    d0 = d if active else D
                    if not supply(mode, t, as_tree(seq, endpoint), d0):
                        continue
                    for a, b, mark in product(VALUES, VALUES,
                                              VALUES if active else (L,)):
                        vals = {2: a, 3: b, 0: mark, 1: L}
                        # Only the prefix goes into the lower callback.
                        c = substitute(w[:bound], lambda x: x >= 2, endpoint, vals)
                        given = operate(mark, d0)
                        actual = supply(mode, t, c, given)
                        # At a stop use the same link marker before ending at p.
                        upper = substitute(w[:bound], lambda _: True, H, vals)
                        full = substitute(w, lambda _: True, H, vals)
                        assert actual == upper and full <= actual
                        count += 1
                        short += full < actual
                        links += active
    assert (count, short, links) == (19530, 658, 10125)
    return count, short, links


if __name__ == "__main__":
    print("typed rows, hits", typed())
    print("comparisons, endpoint cases, failures", test_calls())
    print("guard cases, strict lower bounds, active links", guard_tests())
