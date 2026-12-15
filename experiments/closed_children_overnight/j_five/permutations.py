"""Order-five repeated matching at J. Bounded checks of the permutation family."""
from itertools import permutations
import sys

from replay import G, I, J, K, ROW, S, accepts, arrow, lam, normal, o, order, pack
from deletion import P, R, left, right


def types(k):
    cb = arrow(P, *([S] * k), o)
    host = arrow(cb, o)
    return cb, host, arrow(host, R, o)


def width(term):
    """Count arrow variables free at each subterm, including partial applications."""
    if term.head == 'var':
        names = {term} if term.ty != o else set()
        return names, len(names)
    if term.head == 'lam':
        v, t = term.args
        names, n = width(t)
        return names - {v}, n
    a, b = term.args
    la, n = width(a)
    lb, m = width(b)
    return la | lb, max(n, m, len(la | lb))


def check_long(t):
    if t.ty != o:
        assert t.head == 'lam'
        check_long(t.args[1])
        return
    while t.head == 'app':
        check_long(t.args[1])
        t = t.args[0]
    assert t.head == 'var'


def witness(k, words, skip_f=None, skip_h=None, prepare=True):
    """One site per permutation. Move all but its last unary use to the prefix."""
    _, a, _ = types(k)

    def build(y, c):
        def go(i, selectors, jumps):
            if i == len(words):
                def first(x, z):
                    for f in reversed(selectors):
                        x = f(x, z)
                    return x

                def visit(x):
                    for h in reversed(jumps):
                        x = h(x)
                    return x
                return c(lam([o, o], first), lam([o], visit))

            w = words[i]

            def bind(f, *h):
                fs = selectors if skip_f == i else selectors + [f]
                slots = [h[j] for j in w]
                split = k-1 if prepare else 0
                end = slots[split:] if skip_h != i else slots[split:-1]
                body = go(i+1, fs, jumps + end)
                for fn in reversed(slots[:split]):
                    body = fn(body)
                return body
            return y(lam([P] + [S]*k, bind))
        return go(0, [], [])
    return lam([a, R], build)


def host(k, word):
    cb, _, _ = types(k)

    def apply(c):
        def send(seen):
            if len(seen) == k:
                return c(right, *([I]*k))

            def give(j):
                if j in seen:
                    return I
                if j == word[len(seen)]:
                    return lam([o], lambda _: send(seen + [j]))
                return lam([o], lambda _: c(left, *([I]*k)))
            return c(left, *(give(j) for j in range(k)))
        return send([])
    return lam([cb], apply)


def rows(k, m, words):
    cb, a, t = types(k)
    assert m.ty == t

    def shape(b, g):
        quiet = lam([cb], lambda c: c(K(K(b)), *([I]*k)))
        read = lam([P, S], lambda f, h: g(h))
        return m(quiet, read)

    yield 'shape', lam([o, G], shape)
    for w in words:
        test = host(k, w)
        assert test.ty == a

        def guard(b, g):
            return m(test, lam([P, S], lambda f, h: g(lam([o], lambda x: f(x, b)))))

        def seek(b, g):
            return m(test, lam([P, S], lambda f, h: f(h(b), g(I))))

        yield ('guard', w), lam([o, G], guard)
        yield ('seek', w), lam([o, G], seek)


def check(k, m, words, bad, product=False):
    check_long(m)
    tests = list(rows(k, m, words))
    assert len(tests) == 2 * len(words) + 1
    for key, t in tests:
        result = normal(t) == normal(ROW)
        assert result == accepts(t) == (key not in bad), (k, key, result, bad)
    if product:
        assert (normal(pack([t for _, t in tests])) == normal(J)) == (not bad)
    return len(tests)


def controls():
    """Try to bypass each guard. Exercise restarts that drop a younger site."""
    k = 2
    _, a, _ = types(k)
    words = [(0, 1), (1, 0)]

    # Both of these use no allocator at all.
    yield lam([a, R], lambda y, c: c(left, lam([o], lambda u: c(right, I)))), {'shape'}
    yield lam([a, R], lambda y, c: c(right, I)), {('guard', w) for w in words}

    # A call to the older h in F causes a further g under the guard.
    def stolen(y, c):
        return y(lam([P, S, S], lambda f, p, q:
                     c(lam([o, o], lambda x, z: p(f(x, z))), lam([o], lambda x: q(x)))))
    yield lam([a, R], stolen), {('guard', w) for w in words} | {('seek', (1, 0))}

    # The younger slot t is visited before the older p. The latter resets
    # the former site. Both slots at each site are eventually read.
    def interleaved(y, c):
        def older(f, p, q):
            def younger(d, s, t):
                guard = lam([o, o], lambda x, z: f(d(x, z), z))
                seek = lam([o], lambda u: t(p(t(q(s(p(u)))))))
                return c(guard, seek)
            return y(lam([P, S, S], younger))
        return y(lam([P, S, S], older))
    yield lam([a, R], interleaved), set()

    # Extra calls inside F and H and a duplicated older slot. Finishing a
    # new site inside H must leave the original H argument unchanged.
    def nested(y, c):
        def older(f, p, q):
            def younger(d, s, t):
                def extra(build):
                    return y(lam([P, S, S], lambda b, r, v: build(r, v)))
                guard = lam([o, o], lambda x, z: extra(lambda r, v: r(v(r(f(d(x, z), z))))))
                seek = lam([o], lambda u: extra(lambda r, v: r(t(p(v(q(s(p(u)))))))))
                return c(guard, seek)
            return y(lam([P, S, S], younger))
        return y(lam([P, S, S], older))
    yield lam([a, R], nested), set()


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    # The lazy model retains Python call frames on long head paths.
    sys.setrecursionlimit(3000)
    nr = products = cases = 0
    for k in range(1, 5):
        words = list(permutations(range(k)))
        assert list(map(order, types(k))) == [3, 4, 5]
        m = witness(k, words)
        assert width(m) == (set(), 2*len(words)+k)
        nr += check(k, m, words, set(), product=True)
        cases += 1
        products += 1
        print(k, len(words), 'sites, width', width(m)[1], 'packed J passed')
        if k > 3:
            continue
        lazy = witness(k, words, prepare=False)
        assert width(lazy)[1] == len(words)*(k+1)+1
        nr += check(k, lazy, words, set())
        cases += 1
        for i, w in enumerate(words):
            for change in [dict(skip_f=i), dict(skip_h=i), dict()]:
                use = words if change else words[:i] + words[i+1:]
                alt = witness(k, use, **change)
                run_pack = i == 0
                nr += check(k, alt, words, {('seek', w)}, product=run_pack)
                cases += 1
                products += run_pack
    for m, bad in controls():
        nr += check(2, m, [(0, 1), (1, 0)], bad, product=True)
        cases += 1
        products += 1
    print('PASS:', cases, 'terms,', nr, 'rows in two evaluators,', products, 'products')


if __name__ == '__main__':
    main()
