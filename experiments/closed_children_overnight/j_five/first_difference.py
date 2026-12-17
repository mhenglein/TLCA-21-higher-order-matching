"""Controls for first_difference.md. Python 3.9+, standard library."""
from itertools import permutations, product

from replay import I, K, S, arrow, lam, normal, o, order
from rows import C, P, Y, left, read, right
from support import check_row


def choose(rows):
    """Build the decision tree. A leaf is an integer index into the holes."""
    keys = {j for _, j in rows}
    if len(keys) == 1:
        return keys.pop()
    sigma = []
    for xs in zip(*(w for w, _ in rows)):
        if len(set(xs)) > 1:
            break
        sigma.append(xs[0])
    k = len(sigma)
    if any(len(w) == k for w, _ in rows):
        raise ValueError("prefix")
    letters = {w[k] for w, _ in rows}
    return tuple(sigma), {a: choose([(w, j) for w, j in rows if w[k] == a])
                          for a in letters}


def query(shape, types, c, zs):
    if isinstance(shape, int):
        return zs[shape]
    sigma, arms = shape

    def item(i, ty):
        if i in sigma:
            assert ty == S
            return I
        a = query(arms.get(i, 0), types, c, zs)
        if ty == P:
            return K(K(a))
        if ty == S:
            return K(a)
        assert ty == o
        return a
    return c(*(item(i, ty) for i, ty in enumerate(types)))


def words():
    # Slots 0..2 are unary, 3..4 binary. Include the first binary as final letter.
    unary = [w for k in range(4) for w in permutations(range(3), k)]
    before = [w + t for w in unary for t in [(), (3,), (4,)]]
    masks = {}
    for w in before:
        masks[w] = (w,) + tuple(w[:i+1] + w[i:] for i, x in enumerate(w) if x < 3)

    def test(t, w):
        if isinstance(t, int):
            return t
        sigma, arms = t
        for a in w:
            if a not in sigma:
                return test(arms.get(a, 0), w)
        return None  # b

    n = m = r = 0
    for a, b in product(before, repeat=2):
        try:
            t = choose([(a, 0), (b, 1)])
        except ValueError:
            assert a == b[:len(a)] or b == a[:len(b)]
            r += 1
            continue
        n += 1
        for i, w in enumerate((a, b)):
            assert all(test(t, v) == i for v in masks[w])
        for w in before:
            if w and w[-1] >= 3:
                for v in masks[w]:
                    assert test(t, v) in (0, 1)
                    m += 1
    assert (n, r, m) == (1994, 310, 195412)
    print("incomparable, comparable and inside checks", n, r, m)


def nested():
    # Four before inputs and two branching slots. One proper initial
    # segment ends only on a group where all choices already agree.
    xs = [P, P, S, S, S, S, o]
    data = [((2, 3, 4), 0), ((2, 3, 5), 1), ((2, 4), 2), ((2, 4, 3), 2)]
    tree = choose(data)

    def trial(w, last):
        def with_holes(b, a, d, e):
            def app(*fs):
                t = b
                if last:
                    t = fs[last - 1](b, b)
                for j in reversed(w + w):
                    t = fs[j](fs[j](t))
                return t
            return query(tree, xs, lam(xs, app), (a, d, e))
        v = normal(lam([o]*4, with_holes))
        return [v == normal(lam([o]*4, lambda b, *zs: zs[i])) for i in range(3)]

    for w, i in data:
        assert trial(w, 0) == [k == i for k in range(3)]
    for w in ((), (2,), (2, 3), (5, 4), (4, 2, 5)):
        for last in (1, 2):
            assert sum(trial(w, last)) == 1
    assert not any(trial((2,), 0))
    print("nested choice and repeated reads passed")


def limit():
    def supplies(i, b, g, p):
        if i == 0:
            return (lam([C], lambda c: c(left, I)),
                    lam([P, S], lambda f, u: g(lam([o], lambda x: f(u(x), b)))))
        if i == 1:
            return (lam([C], lambda c: c(K(K(b)), K(c(right, I)))),
                    lam([P, S], lambda f, u: u(g(lam([o], lambda x: f(b, x))))))
        return lam([C], lambda c: c(left, K(b))), lam([P, S], lambda f, u: f(p, b))

    body = lam([Y, C], lambda y, e: y(e))
    assert order(body.ty) == 5
    for i in range(3):
        check_row(read(lambda *args: body(*supplies(i, *args)), int(i == 2)), True)

        def test(b, l, r, pin):
            y, _ = supplies(i, b, lam([S], lambda w: b), pin)
            return y(lam([P, S], lambda f, u: u(f(l, r))))
        assert normal(lam([o]*4, test)) == normal(lam([o]*4, lambda b, l, r, p: (l, r, b)[i]))

    # Direct checks of the two projections and the independent constant
    # used in the relation. 0 is b, 1 and 2 the holes, 3 is p.
    def related(t):
        return 0 in t or t[0] == t[1]

    dom = list(filter(related, product(range(4), repeat=3)))
    for a, b in product(dom, repeat=2):
        assert related((a[0], 0, a[2]))
        for t in range(4):
            assert related((b[0], t, 0))
    assert not any(related((1, 2, t)) for t in [1, 2, 3])
    print("comparable example and ground relation passed", len(dom))


def larger():
    types = [P, S, S]
    ct, et = arrow(*types, o), arrow(P, P, o)
    yt = arrow(ct, et, o)
    body = lam([yt, ct, o], lambda y, e, b: y(e, lam([P, P], lambda a, h: a(b, b))))
    assert order(body.ty) == 5 and order(yt) == 4 and order(et) == order(ct) == 3
    tree = choose([((1,), 0), ((2,), 1)])

    def call(i, b, g, p, edit):
        miss = K(K(b))

        def at(c, d):
            if i == 0:
                return c(miss, K(d(K(K(c(left, I, K(b)))), miss)), K(b))
            if i == 1:
                return c(miss, K(b), K(d(K(K(c(right, K(b), I))), miss)))
            return c(left, K(b), K(b))

        def given(f, u, v):
            if i == 0:
                return u(g(lam([o], lambda x: f(x, b))))
            if i == 1:
                return v(g(lam([o], lambda x: f(b, x))))
            return f(p, b)

        old = lam(types, given)
        if not edit:
            return body(lam([ct, et], at), old, b)

        def changed(f, u, v):
            def op(l, r):
                # On these three rows the expression P contains no old
                # unaries. G and u are retained as separate guards.
                if edit == 'drop':
                    q = lam([o, o], lambda a, h: old(miss, K(a), K(h)))
                else:
                    q = lam([o, o], lambda a, h: query(tree, types, old, (a, h)))
                # This choice also hits on all new shift tests.
                answer = old(f, u, v)
                x = q(f(l, answer), f(answer, r))
                return lam([o], lambda z: f(z, z))(q(x, x))
            return old(lam([o, o], op), u, v)
        return body(lam([ct, et], at), lam(types, changed), b)

    for i, mode in product(range(3), (None, 'drop', 'full')):
        row = read(lambda *args: call(i, *args, mode), int(i == 2))
        check_row(row, i != 2 or mode != 'drop')
    print("two large callbacks and the missing inside letter passed")


if __name__ == "__main__":
    words()
    nested()
    limit()
    larger()
