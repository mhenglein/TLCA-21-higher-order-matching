"""The restricted compression in triangle.md. No packages or external solver."""
from functools import lru_cache
from itertools import combinations, permutations

from one import B, H, T, first
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, check_row, left, read, right

PAIRS = tuple(combinations(range(3), 2))
C = arrow(P, P, P, o, o)
Y = arrow(C, o)
D = arrow(S, o, o)


def paths(k):
    return [tuple(i for i in range(k) if t in PAIRS[i % 3]) for t in range(3)]


def row(k, path, mark):
    return tuple(H if i == mark else T if i < mark and i in path else B
                 for i in range(k))


def lower_check(k):
    # Independent relaxation. Choose any pair at each occurrence,
    # allowing the pairs to come in any order. Each occurrence can
    # be given its own fresh variable and its own implementation.
    # Record all effects on all 2k rows, preserving implementations
    # with H on some rows even when not using those hits immediately.
    tracks = paths(k)
    data = [row(k, w, i) for w in tracks for i in w]
    masks = []
    base = 0
    for w in tracks:
        masks.append(((1 << len(w))-1) << base)
        base += len(w)
    assert base == len(data) == 2*k
    options = set()
    for n in range(1, k+1):
        for word in permutations(range(k), n):
            act = [first(word, r) for r in data]
            hit = sum(1 << i for i, a in enumerate(act) if a == H)
            miss = sum(1 << i for i, a in enumerate(act) if a == B)
            for t, u in PAIRS:
                support = masks[t] | masks[u]
                veto = miss & support
                # Paying for one test can cover all hit rows of its track.
                # It can be preferable not to use a hit until a later step.
                for m in (masks[t], masks[u], support):
                    take = hit & m
                    if take:
                        options.add((veto, take))

    @lru_cache(None)
    def visit(todo):
        if not todo:
            return 0
        best = 3*k
        for veto, take in options:
            if todo & veto or not todo & take:
                continue
            # Do not charge a track with no remaining hit in this step.
            cost = sum(bool(todo & take & v) for v in masks)
            best = min(best, cost + visit(todo & ~take))
        return best

    value = visit((1 << (2*k))-1)
    assert value == 2*k-2, (k, value)
    print('relaxed optimum', k, value, 'profiles', len(options),
          'states', visit.cache_info().currsize)


def assignment(k, words, t, index):
    i, j, last = k-3, k-2, k-1
    w = words[t]
    if last in w and j in w and index == last:
        return j
    if last in w and i in w and index == i:
        return last
    return index


def printed(k, alternative):
    def outer(y, r, *xs):
        def cb(f, h, d, z):
            if alternative:
                return f(h(xs[0](z), xs[1](z)), xs[2](z))
            for i in reversed(range(k)):
                fn = (f, h, d)[i % 3]
                z = r(lam([o], lambda v: fn(xs[i](v), v)), z)
            return z
        return y(lam([P, P, P, o], cb))
    return lam([Y, D]+[S]*(3 if alternative else k), outer)


def check_terms(k):
    words = paths(k)
    r = lam([S, o], lambda f, z: f(z))
    old, new = printed(k, False), printed(k, True)
    assert [order(t) for t in (P, C, D, Y, J.ty, old.ty, new.ty)] == [2, 3, 3, 4, 4, 5, 5]
    i, j, last = k-3, k-2, k-1
    maps = [(a,) for a in range(k)]
    maps[j], maps[last] = (j, last), (i, last)

    def test(t, vec, m, use_other):
        def body(b, g, p):
            def supplied(c):
                if t is None:
                    return g(lam([o], lambda x: c(left, left, left, x)))
                return c(*(left if t in pair else right for pair in PAIRS), b)
            y = lam([C], supplied)
            slots = [[K(b), K(p), I][a] for a in vec]

            def op(w):
                def apply(z):
                    for a in reversed(w):
                        z = slots[a](z)
                    return z
                return lam([o], apply)
            actual = slots if m is None else [op(w) for w in m]
            return (new if use_other else old)(y, r, *actual)
        return read(body, int(t is not None))

    n = 0
    for m, alt in [(None, False), (maps, False), (words, True)]:
        q = test(None, [T]*k, m, alt)
        check_row(q, True)
        n += 1
    goals = set()
    for t, w in enumerate(words):
        for index in w:
            a = row(k, w, index)
            h = assignment(k, words, t, index)
            goal = row(k, w, h)
            goals.add((t, goal))
            other = tuple(H if u == t else B for u in range(3))
            for m, template in ((maps, goal), (words, other)):
                assert all(x == H or y == B or x == y
                           for x, y in zip((first(f, a) for f in m), template))
            for vec, m, alt in [(a, None, False), (a, maps, False),
                                (a, words, True), (goal, None, False), (other, None, True)]:
                check_row(test(t, vec, m, alt), True)
                n += 1
            damaged = list(a)
            damaged[index] = B
            check_row(test(t, damaged, None, False), False)
            n += 1
        assert normal(pack([q, test(t, row(k, w, w[0]), words, True)])) == normal(J)
    assert len(goals) == 2*k-2
    print('typed', k, n, 'tests, 3 products,', len(goals), 'restricted tests, 3 alternative')
    return n


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    for size in (3, 4, 5, 6):
        lower_check(size)
    print('PASS:', sum(check_terms(k) for k in (3, 4, 6, 9)), 'typed tests')
