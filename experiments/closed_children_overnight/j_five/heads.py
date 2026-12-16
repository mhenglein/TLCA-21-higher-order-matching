"""Small controls for heads.md with the standard library, Python 3.9+."""
from itertools import combinations, product

from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, left, right, read, check_row


def op(n):
    return arrow(*([o]*(n+1)))


def pi(n, i):
    assert 0 <= i < n
    return lam([o]*n, lambda *xs: xs[i])


def subsets(xs):
    return (frozenset(y) for n in range(1, len(xs)+1)
            for y in combinations(sorted(xs), n))


def criterion(a, n):
    # Exact selector capacity for the worked example.
    before = frozenset(range(a))
    inside = frozenset(range(a, a+n))

    def split(ts):
        if len(ts) < 2:
            return False
        # A present erasure makes y a constant miss. With only inside
        # inputs, y reading its first slot distinguishes the inputs.
        if not ts & before:
            return True
        return bool(inside-ts)

    assert not split(before | inside)
    count = skips = checks = 0
    for d in subsets(before):
        for t in subsets(before | inside):
            count += 1
            if d <= t or split(d | t):
                skips += 1
                continue
            for s in subsets(t):
                # Only full masks. Check the incidence and exposure conditions.
                if s == t or not split(t):
                    continue
                assert inside - (s | d)
                # s_i realizes the requested selector with distinct inputs.
                checks += 1
    return count, skips, checks


def many(a, n):
    m = a+n
    cty = arrow(op(n), S, S, o, o)
    yty = arrow(cty, o)
    tys = [yty]+[op(m)]*n+[S]*(2*n)

    def build(y, us, ws):
        return y(lam([op(n), S, S, o],
                     lambda f, v, w, z: f(*(u(v(t(w(z)))) for u, t in zip(us, ws)))))

    def body(mode):
        def make(y, *args):
            sels = args[:n]
            us, ws = args[n:n+n], args[n+n:]
            if mode == 'edit':
                common = build(y, us, ws)

                def implementation(i):
                    return lam([o], lambda z: sels[(i+1) % n](
                        *([us[i](z)]*a + [common]*n)))
                us = [implementation(i) for i in range(n)]
            return build(y, us, ws)
        return lam(tys, make)
    original, edited = body('original'), body('edit')
    assert order(original.ty) == order(edited.ty) == 5 and order(J.ty) == 4

    def query(mode, j, which):
        def test(b, g, p):
            def supply(c):
                if j < a:
                    return g(lam([o], lambda z: c(pi(n, 0), I, I, c(pi(n, 1), I, I, z))))
                return c(pi(n, j-a), I, I, c(pi(n, 0), I, I, b))

            sels = [lam([o]*m, lambda *_: b) if j == a+i else pi(m, j)
                    for i in range(n)]
            if j < a:
                locals_ = [I]*(2*n)
            else:
                locals_ = [K(b)]*(2*n)
                i = j-a
                locals_[i] = I if which else K(p)
                if which:
                    locals_[n+i] = K(p)
            fn = edited if mode == 'edit' else original
            return fn(lam([cty], supply), *sels, *locals_)
        return read(test, j >= a)

    trials = []
    for mode in ('original', 'edit', 'compressed'):
        rows = [query(mode, j, k) for j in range(m)
                for k in range(1 if j < a or mode == 'compressed' else 2)]
        for row in rows:
            check_row(row, True)
        trials.extend(rows)
        assert normal(pack([rows[0], rows[-1]])) == normal(J)

    # Test every omission, including its dead branch.
    separated = 0
    for i, j in product(range(n), range(m)):
        def branch(b, g, p):
            hole = lam([o]*m, lambda *_: b) if j == a+i else pi(m, j)
            return hole(*([p if j < a else b]*a + [b if j < a else p]*n))
        check_row(read(branch, 1), j != a+i)
        separated += 1
    return len(trials), separated


def covered():
    # Capture the v at which each tree is evaluated. Force the swapped
    # negative by supplying b in both holes at the constant-hit test.
    def test(index, which, swap, old, values):
        def run(b, g, p):
            before = which is None
            s = pi(3, index)
            x = [left, right, K(K(b))][index]
            w = I
            if not before:
                if which:
                    w = K(p)
                else:
                    x, w = K(K(p)), K(b)
            if old:
                t = g(I) if before else b
                return s(x(w(t), b), x(b, w(t)), t)

            def replace(u, z):
                v = x(u, z)
                branches = [x(w(v), v), x(v, w(v))]
                return s(*branches[::(-1 if swap else 1)], b)

            hit = g(I) if before else p
            return lam([o, o], replace)(*(hit if value else b for value in values))
        return read(run, which is not None)

    passes = failures = 0
    for index in range(3):
        check_row(test(index, None, False, True, ()), True)
        passes += 1
        for swap, u, v in product(range(2), repeat=3):
            expected = bool((u, v, 0)[index])
            check_row(test(index, None, swap, False, (u, v)), expected)
            passes += expected
            failures += not expected
    for index, which in product(range(2), repeat=2):
        check_row(test(index, which, False, True, ()), True)
        passes += 1
        for swap, u, v in product(range(2), repeat=3):
            expected = bool(not swap or not which or (u, v)[index])
            check_row(test(index, which, swap, False, (u, v)), expected)
            passes += expected
            failures += not expected
    print('Two filled trees, including swapped controls:', passes, 'hits,', failures, 'misses')


if __name__ == '__main__':
    for a, n in ((1, 3), (2, 3), (3, 4), (3, 6)):
        print('Classes, inputs:', a, n, 'criterion (pairs, skipped, selectors)',
              criterion(a, n), 'typed (bodies, queries)', many(a, n))
    covered()
