"""Small reconstruction and obstruction checks for nested.md, Python >= 3.9."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from rows import G, S, K, I, P, J, check_row, arrow, lam, left, right, normal, o, order, read
from replay import pack


# Local indices 0,1 binary, 2,3 unary, 4 ground. A tree uses (head, children).
# A leaf integer is an input hole (>=2) or the spare (0).
AR = (2, 2, 1, 1, 0)
end = (4, ())
v, w = (2, (end,)), (3, (end,))
T = (0, ((1, (v, w)), (1, (w, v))))


def run(tree, xs):
    while not isinstance(tree, int):
        x, sons = tree
        if xs[x] < 2:
            return xs[x]
        tree = sons[xs[x]-2]
    return tree


def node(path):
    t = T
    for j in path:
        t = t[1][j]
    return t


def pathrow(path, hit):
    xs = [0]*len(AR)
    for i, j in enumerate(path):
        x = node(path[:i])[0]
        xs[x] = j+2
    if hit:
        xs[node(path)[0]] = 1
    return tuple(xs)


def paths(path=()):
    yield path
    for j, _ in enumerate(node(path)[1]):
        yield from paths(path + (j,))


PATHS = list(paths())


def first_miss(xs):
    path = ()
    while xs[node(path)[0]]:
        path += (xs[node(path)[0]]-2,)
    return path


def proxies(starts):
    # Use the first-order prefix tree then stop at the next block.
    def expr(x):
        def original():
            return x, tuple(range(2, 2+AR[x]))

        def send(path, letter):
            if path in starts:
                return letter
            i, sons = node(path)
            return i, tuple(send(path + (j,), letter) for j in range(len(sons)))

        targets = {p for p in starts if node(p)[0] == x}

        def guard(path):
            if path in targets:
                return x, tuple(send(path + (j,), j+2) for j in range(AR[x]))
            if not any(p[:len(path)] == path for p in targets):
                return original()
            i, sons = node(path)
            return i, tuple(guard(path + (j,)) for j in range(len(sons)))
        return guard(())
    return [expr(i) for i in range(len(AR))]


def reconstruct():
    # Orientations at both binary nodes are independent. Every nonempty
    # path supplies one return with the other columns set to misses.
    opts = list(product((0, 2, 3), (0, 2, 3), (0, 2), (0, 2), (0,)))
    totals = [0, 0]
    repeated = 0
    for originals in combinations_with_replacement(opts, 2):
        miss = [first_miss(q) for q in originals]
        starts = {(), *miss}
        assert len(starts) <= 1 + len(originals)
        ps = proxies(starts)
        repeated += len({node(p)[0] for p in starts}) != len(starts)
        supp = [{i for i, q in enumerate(originals) if q[j]} for j in range(len(AR))]
        nested = all(a <= b or b <= a for a in supp for b in supp)
        for weaken in (False, True):
            if not weaken and not nested:
                continue
            totals[weaken] += 1
            qs = [pathrow(p, False) for p in miss] if weaken else originals
            for q in qs:
                for p, x in zip(ps, q):
                    if x:
                        assert run(p, q) == x
            for path in PATHS:
                old = pathrow(path, True)
                stop = max((s for s in starts if path[:len(s)] == s), key=len)
                new = pathrow(stop, True)
                actual = tuple(run(p, old) for p in ps)
                assert run(T, old) == run(T, new) == run(T, actual) == 1
                assert all(not x or y == 1 or y == x for x, y in zip(new, actual))
    assert repeated
    print('prefix guards', totals, 'pairs,', len(PATHS), 'returns each,', repeated,
          'pairs with a repeated start label')
    return sum(totals)*len(PATHS)


def minimum(k, weaken):
    # Independent saturation of unary words. For each allowed word the
    # two masks record where it is K p and where it is K b on the returns.
    # A proxy with a preserved original identity must end in its input.
    actions = set()
    for parity in (0, 1):
        masks = {(0, 0)}
        while True:
            n = len(masks)
            for j in range(k):
                if weaken or j % 2 == parity:
                    bit = 1 << j
                    later = ~((bit << 1)-1)
                    masks.update((bit | (hit & later), (bit-1) | (miss & later))
                                 for hit, miss in list(masks))
            if len(masks) == n:
                break
        actions.update(masks)

    @lru_cache(None)
    def dp(pending):
        if not pending:
            return 0
        # A first advertised hit may be delayed beyond an actual K p.
        best = k+1
        for hit, miss in actions:
            if miss & pending:
                continue
            allowed = take = hit & pending
            while take:
                best = min(best, 1+dp(pending ^ take))
                take = (take-1) & allowed
        return best

    return dp((1 << k)-1)


def alternating(k):
    a = arrow(G, o)
    ty = arrow(a, a, S, o, o)
    assert [order(t) for t in (S, G, a, ty)] == [2, 3, 4, 5]

    def solve(l, r, h, z):
        def chain(xs):
            if len(xs) == k:
                ans = z
                for x in reversed(xs):
                    ans = x(ans)
                return h(ans)
            op = (l, r)[len(xs) % 2]
            return op(lam([S], lambda x: chain(xs + [x])))
        return chain([])
    solution = lam([a, a, S, o], solve)
    assert solution.ty == ty

    def given(b, g):
        W = lam([G], lambda d: d(K(d(I))))
        E = lam([G], lambda d: d(I))
        O = lam([G], lambda d: d(K(b)))
        if color == 0:
            return solution(W, W, I, g(I))
        return solution(E, O, K(g(I)), b) if color == 1 else solution(O, E, K(g(I)), b)
    tests = []
    for color in range(3):
        tests.append(lam([o, G], given))
        check_row(tests[-1], True)
    assert normal(pack(tests)) == normal(J)
    # The proxy for the weakened cut.
    def combined(b, g, p):
        ans = p if i == -1 else b
        for j in reversed(range(k)):
            ans = (I if j < i or i == -1 else K(p) if j == i else K(b))(ans)
        return ans
    for i in range(-1, k):
        check_row(read(combined, 1), True)
    assert minimum(k, False) == k and minimum(k, True) == 1


def through():
    def actual(b, g, p):
        x, y = (K(p), K(K(b))) if not t else (K(b), (left, right)[t-1])
        if weaken:
            y = K(K(b))
        if t == 0:
            return x(b)
        return g(lam([o], lambda u: y(u, b) if t == 1 else y(b, u)))

    for t, weaken in product(range(3), (False, True)):
        check_row(read(actual, int(t == 0)), not t or not weaken)

    # Look through g. A hole of each polarity separates the tuples.
    for t in range(3):
        def check(b, g, p):
            f, y = K(p), K(K(b))
            return f(b) if t == 0 else y(b, b)
        check_row(read(check, 1), t == 0)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    count = reconstruct()
    sizes = list(range(2, 9))
    for k in sizes:
        alternating(k)
    through()
    print('PASS:', count, 'reconstructions, minimum k versus 1 for k=2..8, 7 products, 9 look-through controls')
