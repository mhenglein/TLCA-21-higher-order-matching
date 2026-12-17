"""Small controls for linked_trees.md. Standard library, Python 3.9+."""
from itertools import product

from branch_sites import D, H, L, R, LINK, LINK_AR, P3, at, bracket, enter, trees
from link_deadlines import E, F, Y, parameters
from one_line import Block, X, backwards
from replay import I, K, S, arrow, lam, o, order
from rows import P, read
from support import check_row


Z = arrow(E, S, S, P, P, o)
ALPHA = 'dear'


def words(length):
    for n in range(length+1):
        for letters in product(ALPHA, repeat=n):
            yield ''.join(letters)


def give(i, word, b, g, p):
    y, _, f, _ = parameters(i, b, g, p, False)

    def supplied(c, d, e, a, r):
        def act(v):
            for letter in reversed(word):
                if letter == "d":
                    v = d(v)
                if letter == "e":
                    v = e(v)
                if letter == "a":
                    v = a(v, b)
                if letter == "r":
                    v = r(v, b)
            return v

        aw = lam([o], act)
        if i == 0:
            return c(aw, I)
        if i == 1:
            return c(lam([o], lambda v: a(b, r(b, v))), K(b))
        if i == 2:
            return c(aw, K(b))
        return c(K(b), K(c(aw, I)))
    return y, lam([E, S, S, P, P], supplied), f, b


def answer():
    def body(y, z, f, b):
        def use(x, u):
            def pair(zeta, k):
                h = lam([o], lambda v: k(x(v, b)))
                arg = lam([o, o], lambda l, r: zeta(x(l, r)))
                return f(h, arg)
            return z(lam([S, S], pair), u, u, x, x)
        return y(lam([P, S], use))
    return lam([Y, Z, F, o], body)


def criterion(w):
    return bool(w) and w[0] in "de"


def typed():
    term = answer()
    assert [order(t) for t in (Y, Z, F, term.ty)] == [4, 4, 3, 5]
    count = wins = 0
    for w in words(3):
        for i in range(4):
            row = read(lambda *vs: term(*give(i, w, *vs)), int(i >= 2))
            check_row(row, i != 2 or criterion(w))
            count += 1
        wins += criterion(w)
    assert (count, wins) == (340, 42)
    return count, wins


def act(w, arg, upper=False):
    for q in w:
        k = arg[ALPHA.index(q)]
        if k == R:
            return H if upper else D
        if k != L:
            return k
    return L


def comparisons():
    count = hits = 0
    callbacks = trees((1, 1))
    for w, arg in product(words(2), product(range(3), range(3), range(4), range(4))):
        low, high = act(w, arg), act(w, arg, True)
        for c in callbacks:
            val = at(c, (low, L))
            up = at(c, (high, L))
            x, y = at(c, (low, D)), at(c, (D, val))
            assert not (x or y) or up
            assert not y or at(c, (D, H))
            count += 2
            hits += x+y
    assert (count, hits) == (60480, 16240)
    return count, hits


def scalar():
    """Only the active line, keeping the two decisive block signatures."""
    answer_set = {}
    checks = 0
    for w in words(5):
        route = tuple(dict.fromkeys(ALPHA.index(q) for q in w))
        if route not in answer_set:
            z = Block("n", ((0,),), (route,), "ppss")
            answer_set[route] = backwards([z, X])[0]
        assert answer_set[route] == criterion(w), w
        checks += 1
    assert (len(answer_set), checks) == (65, 1365)
    return len(answer_set), checks


# Real functional links and final arguments using the nested bracket of branch_sites.


def functional_call(term, nested):
    fy = arrow(E, LINK, LINK, LINK, LINK, o)
    ff = arrow(LINK, LINK, o)

    def body(y, z, f, b):
        def enc(q):
            if not nested:
                return lam([P3, o, o], lambda h, l, r: q(l, r))
            return lam([P3, o, o], lambda h, l, r: h(q(l, r), q(l, r), b))

        def unary(d):
            return enc(lam([o, o], lambda l, r: d(l)))

        def zv(c, d, e, a, r):
            return z(c, unary(d), unary(e), enc(a), enc(r))

        def fv(h, x):
            return f(unary(h), enc(x))
        return term(y, lam([E, S, S, P, P], zv), lam([S, P], fv), b)
    return lam([Y, fy, ff, o], body)


def higher(i, word, b, g, p):
    y, z, f, _ = give(i, word, b, g, p)

    def unary(d):
        return lam([o], lambda v: enter(d, v, b))

    def binary(d):
        return lam([o, o], lambda l, r: enter(d, l, r))

    def zv(c, d, e, a, r):
        return z(c, unary(d), unary(e), binary(a), binary(r))

    def fv(h, x):
        return f(unary(h), binary(x))
    return y, lam([E, LINK, LINK, LINK, LINK], zv), lam([LINK, LINK], fv), b


def higher_tests():
    count = 0
    for nested in (False, True):
        term = functional_call(answer(), nested)
        assert order(term.ty) == 5
        for w, i in product(words(2), range(4)):
            row = read(lambda *vs: term(*higher(i, w, *vs)), int(i >= 2))
            check_row(row, i != 2 or criterion(w))
            count += 1
    # Coverage on X. If the common head is f, every B node actually
    # used must have an A head. The only possible children are leaves.
    options = trees(LINK_AR, inside=False)
    pairs = common = 0
    for a, b in product(options, repeat=2):
        if bracket(a, L, D) != L or bracket(b, D, R) != R:
            continue
        pairs += 1
        if not a[0] and not b[0]:
            common += 1
            assert a[1] == a[2] == (1,)
            assert b[2] == (2,) or (b[1] == (2,) and b[2] == (1,))
    assert (count, pairs, common) == (168, 52, 36)
    return count, pairs, common


if __name__ == "__main__":
    print("typed rows, positives", typed())
    print("Z argument cases and hits", comparisons())
    print("first lists, words", scalar())
    print("higher rows, covered pairs, common f", higher_tests())
