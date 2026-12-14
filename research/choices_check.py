"""Check the two-callback comparison independently on raw bit tables.

No definability filters are used. A base predicate is a subset of two
points. The relation on functions requires implication on every pair
of related inputs. Y and Z are compared on all related callback pairs.
"""

from itertools import product

B = range(2)
D = tuple(product(B, repeat=2))
K = tuple(product(B, repeat=4))
I = D.index((0, 1))
CONSTANT = tuple(D.index((x, x)) for x in B)


def y(k, other):
    choice = tuple(other[CONSTANT[v]] for v in B)
    return k[D.index(choice)]


def z(k, other):
    v = other[CONSTANT[k[I]]]
    return k[CONSTANT[v]]


def pairs(tables, inputs, ok):
    return [(f, g) for f, g in product(tables, repeat=2)
            if all(ok(f[i], g[j]) for i, j in inputs)]


def comparison():
    count = 0
    for p, q in product(D, repeat=2):
        def ok(a, b):
            return not p[a] or q[b]

        ground = [(a, b) for a, b in product(B, repeat=2) if ok(a, b)]
        unary = [(D.index(f), D.index(g)) for f, g in pairs(D, ground, ok)]
        callbacks = pairs(K, unary, ok)
        for (k, v), (other, w) in product(callbacks, repeat=2):
            assert ok(y(k, other), z(v, w))
            count += 1
    return count


def example():
    def arg(a, b):
        return a(lambda v: b(lambda _: v))

    def alt(a, b):
        return a(lambda _: b(lambda _: a(lambda t: t)))

    def one(q):
        return "f" + q("x")

    def two(q):
        return q(q("x"))

    def last(r):
        return "g" + r("d")

    answers = arg(one, last), alt(two, last), arg(two, last)
    assert answers == ("fgx", "gx", "ggx")
    return answers


if __name__ == "__main__":
    print(comparison(), "comparisons")
    print("first, second, forced without a gate", example())
