"""Checks for opposite_cut.md. Python 3.9+, no external packages."""
from collections import Counter
from itertools import combinations, permutations, product

from replay import I, K, S, arrow, lam, o, order
from rows import C, P, left, read, right
from support import check_row

Z = arrow(C, o)
CALL = arrow(S, S, o)
Y = arrow(P, CALL, o)


def types(q):
    return [Z, Y, arrow(*([S]*(q+1) + [o])), o]


def supplies(i, q, b, g, p):
    zero, miss = K(b), K(K(b))

    def start(c):
        return (c(left, I), c(right, I), c(left, zero))[i] if i < 3 else (
            c(miss, K(c(left, I))))

    def send(d, c):
        a = lam([o], lambda z: d(z, b))
        r = lam([o], lambda z: d(b, z))
        if i < 3:
            return (c(I, a), c(r, zero), c(zero, a))[i]
        return c(a, zero)

    def finish(v, *fs):
        if i < 3:
            return (g(lam([o], lambda z: fs[0](v(z)))),
                    g(lam([o], fs[0])), v(p))[i]
        return fs[i-3](p)

    return lam([C], start), lam([P, CALL], send), lam([S]*(q+1), finish), b


def chain(fields):
    def act(z):
        for u in reversed(fields):
            z = u(z)
        return z
    return lam([o], act)


# Use positive indices for u, negative indices for h.
def body(k, words, sources):
    def build(start, send, end, b):
        def allocate(xs, us):
            if len(xs) < k:
                return start(lam([P, S], lambda x, u: allocate(xs+[x], us+[u])))

            def use(hs, vs):
                if len(hs) < len(sources):
                    j = sources[len(hs)]
                    d = (dict(L=left, R=right, D=K(K(b)))[j]
                         if isinstance(j, str) else xs[j-1])
                    return send(d, lam([S, S], lambda h, v: use(hs+[h], vs+[v])))
                return end(chain(vs), *(
                    chain([us[j-1] if j > 0 else hs[-j-1] for j in w])
                    for w in words))
            return use([], [])
        return allocate([], [])
    return lam(types(len(words)), build)


def check(k, words, sources, bits):
    obj = body(k, words, sources)
    q = len(words)
    assert obj.ty == arrow(*types(q), o) and order(obj.ty) == 5
    assert list(map(order, types(q))) == [4, 4, 3, 1]
    assert len(bits) == 3+q
    for i, bit in enumerate(bits):
        row = read(lambda *args: obj(*supplies(i, q, *args)), int(i >= 2))
        check_row(row, bit == '1')
    return len(bits)


def prior(w, j):
    return {a for a in w[:w.index(-j)] if a > 0}


def edges(words, m):
    return [set.intersection(*(prior(w, j) for w in words if -j in w))
            for j in range(1, m+1)]


def transversal(k, demands):
    for size in range(k+1):
        for ss in combinations(range(1, k+1), size):
            if all(set(ss) & e for e in demands):
                return ss
    return None


def pairs(seq):
    return tuple(x for i in seq for x in (i, -i))


def example_checks():
    rows = 0
    for k in range(1, 6):
        js = tuple(range(1, k+1))
        words = pairs(js), pairs(js[::-1])
        assert edges(words, k) == [{i} for i in js]
        rows += check(k, words, js, '11111')
        rows += check(k, words, (1,)*k, '11111' if k == 1 else '11110')
        rows += check(k, tuple((1,)+w for w in words), (1,)*k, '11111')
        for j in js:
            for t in ('L', 'R', 'D', *js):
                ds = tuple(t if i == j else i for i in js)
                if isinstance(t, str):
                    bits = dict(L='10111', R='01000', D='00000')[t]
                else:
                    bits = '111' + str(int(t <= j)) + str(int(t >= j))
                rows += check(k, words, ds, bits)
    # One impossible demand despite two nonempty separate prefixes.
    words = ((1, -1), (2, -1))
    assert edges(words, 1) == [set()]
    rows += check(2, words, (1,), '11110')
    rows += check(2, words, (2,), '11101')
    # One track per demand. Repeated guard and omitted tests are intentional.
    triangle = ({1, 2}, {2, 3}, {1, 3})
    words = ((1, 2, 1, -1, 3, -1, -2, -3), (2, 3, -2), (1, 3, -3))
    assert tuple(edges(words, 3)) == triangle
    assert transversal(3, triangle) == (1, 2)
    rows += check(3, words, (1, 2, 1), '111111')
    for choice in range(1, 4):
        rows += check(3, words, (choice,)*3, '111' + ''.join(
            str(int(choice in e)) for e in triangle))
    return rows

def word_checks():
    counts = Counter()
    for k in range(1, 7):
        first = tuple(range(1, k+1))
        for second in permutations(first):
            ds = edges((pairs(first), pairs(second)), k)
            minimal = {j for j, d in enumerate(ds, 1) if d == {j}}
            assert all(minimal & d for d in ds)
            assert set(transversal(k, ds)) == minimal
            counts[len(minimal)] += 1
    return counts


def subsets(k):
    return [set(j+1 for j, x in enumerate(bits) if x)
            for bits in product((0, 1), repeat=k)]


def systems():
    # Realize every list of three requirements on three old variables.
    # Compare the formula with direct enumeration of all raw allocations
    # on every assignment to the three guards.
    profiles = subsets(3)
    counts = Counter()
    for demands in product(profiles, repeat=3):
        words = []
        for j, e in enumerate(demands, 1):
            rest = sorted({1, 2, 3} - e) + [-i for i in range(1, 4) if i != j]
            words.append((*sorted(e), -j, *rest))
        assert edges(words, 3) == list(demands)
        allowed = transversal(3, demands)

        def test(w, chosen, guards):
            for i in w:
                if i > 0 and i not in guards:
                    return True
                if i < 0 and chosen[-i-1] not in guards:
                    return False
            return True

        costs = []
        for ds in product((1, 2, 3), repeat=3):
            ok = all(test(w, ds, p) for w in words for p in profiles)
            assert ok == all(x in d for x, d in zip(ds, demands))
            if ok:
                costs.append(len(set(ds)))
        best = min(costs, default=None)
        assert best == (None if allowed is None else len(allowed))
        counts[best] += 1
    return counts


if __name__ == '__main__':
    print('typed rows', example_checks())
    print('permutation pairs by minimum', word_checks())
    print('three demands by minimum', systems())
