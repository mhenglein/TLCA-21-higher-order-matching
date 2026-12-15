"""Finite checks for the unary edit at J. Run from the root with python3 -B."""
from replay import G, I, K, ROW, S, accepts, arrow, lam, normal, o, order, pack

C = arrow(S, o, S, o)
H = arrow(C, o)
P = arrow(o, o, o)
R = arrow(P, S, o)
A = arrow(R, o)
left = lam([o, o], lambda x, y: x)
right = lam([o, o], lambda x, y: y)


def hit(row):
    assert row.ty == ROW.ty
    syntax = normal(row) == normal(ROW)
    assert syntax == accepts(row)
    return syntax


def trial(inside, make):
    """For inside tests open g on a fresh bound name and require that name."""
    def build(b, g):
        if inside:
            return g(lam([o], lambda pin: make(b, g, pin)))
        return make(b, g, g(I))
    return lam([o, G], build)


def supply(index, c, b, g, inside):
    z = g(I) if inside else b
    if index == 0:
        return b
    if index == 1:
        return c(I, b, I)
    if index == 2:
        return c(K(z), z, I)
    if index == 3:
        return c(I, b, lam([o], lambda x: c(K(x), x, K(z))))
    if index == 4:
        # Nested re-entry, returning first or second saved argument.
        return c(lam([o], lambda x: c(I, x, lam([o], lambda y: c(K(y), z, K(x))))),
                 z, lam([o], lambda u: c(K(u), b, I)))
    if index == 5:
        return c(lam([o], lambda x: c(I, x, I)), c(I, b, I),
                 lam([o], lambda y: c(K(y), y, K(y))))
    raise ValueError(index)


def observe(index, f, x, h, b, g, w):
    return (
        lambda: w,
        lambda: h(f(h(w))),
        lambda: f(h(x)),
        lambda: g(lam([o], lambda u: h(f(u)))),
        lambda: f(h(g(lam([o], lambda u: f(h(u)))))),
        lambda: g(lam([o], lambda u: h(f(x)))),
        lambda: h(g(lam([o], lambda u: f(g(lam([o], lambda v: u)))))),
        lambda: f(g(lam([o], lambda u: h(w)))),
        lambda: g(lam([o], lambda u: f(h(f(h(b)))))),
        lambda: f(h(g(lam([o], lambda u: h(f(w)))))),
    )[index]()


def check_unary():
    count = successes = strict = 0
    for inside in [False, True]:
        for t in range(10):
            def call(s):
                def build(b, g, w):
                    c = lam([S, o, S], lambda f, x, h: observe(t, f, x, h, b, g, w))
                    a = lam([C], lambda k: supply(s, k, b, g, inside))
                    assert c.ty == C and a.ty == H
                    return a(c)
                return hit(trial(inside, build))
            edited = call(1)
            for s in range(6):
                before = call(s)
                assert not before or edited
                count += 1
                successes += before
                strict += edited and not before
    print(count, 'unary comparisons,', successes, 'old hits,', strict, 'new hits')

    # Supplying g before, or pin inside, can invalidate the edit.
    for inside in [False, True]:
        def illegal(b, g, w):
            return lam([C], lambda c: w)(lam([S, o, S], lambda f, x, h: x))
        assert hit(trial(inside, illegal))
        assert not hit(trial(inside, lambda b, g, w: b))


def check_mixed():
    # One host, different callbacks. Its second call uses the other projection.
    a = lam([R], lambda c: c(left, lam([o], lambda u: c(right, I))))
    assert a.ty == A
    t = arrow(A, R, o)
    candidate = lam([A, R], lambda y, c: y(c))
    assert candidate.ty == t and order(t) == 5

    def rows(m):
        def first(b, g):
            return m(a, lam([P, S], lambda f, h: f(g(I), b)))

        def second(b, g):
            return m(a, lam([P, S], lambda f, h: f(h(b), g(I))))

        return [lam([o, G], first), lam([o, G], second)]

    assert [hit(row) for row in rows(candidate)] == [True, True]
    assert normal(pack(rows(candidate))) == normal(lam([G], lambda g: g(I)))

    # All closed choices over b of a single pair at types P,S.
    answers = []
    for i in range(3):
        for j in range(2):
            def edited(which, b, g):
                f = [left, right, K(K(b))][i]
                h = [I, K(b)][j]
                m = lam([A, R], lambda y, c: c(f, h))
                return rows(m)[which](b, g)
            pair = [hit(lam([o, G], lambda b, g: edited(which, b, g)))
                    for which in [0, 1]]
            answers.append(pair)
    assert answers == [[True, False]]*2 + [[False, True]]*2 + [[False, False]]*2
    print('Two hits together with re-entry, no fixed pair among', len(answers))


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    assert [order(t) for t in (C, H, P, R, A)] == [3, 4, 2, 3, 4]
    check_unary()
    check_mixed()
    print('PASS: unary edit and its binary boundary in two evaluators')


if __name__ == '__main__':
    main()
