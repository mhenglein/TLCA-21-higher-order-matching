"""Finite cross-check of the four trial environments in TwinInput.lean."""

from functools import cache
from itertools import product


def identity(x):
    return x


def const(x):
    return lambda _: x


def first(k, l):
    return k(lambda x: l(const(x)))


def second(k, l):
    return k(lambda _: l(lambda _: k(identity)))


def repeat(c, m):
    return m(identity, cache(lambda z: m(cache(lambda u: c(const(u), identity)), const(z))))


def left(c, m):
    return m(lambda u: c(const(u), identity), identity)


def right(c, m):
    return m(identity, lambda u: c(const(u), identity))


def dark(*_):
    return "d"


ROWS = [(repeat, first, lambda p, q: p),
        (left, first, lambda p, q: p),
        (right, second, lambda p, q: q),
        (dark, dark, lambda p, q: dark)]


def scan(j, y, a, b):
    def gate(seen, xs):
        def arg(i):
            return (lambda f: f(xs[i])) if i in seen else const(xs[i])
        return y(arg(0), arg(1))

    def visit(seen, x):
        def branch(i, k):
            if i in seen:
                return x if j == i else k(identity)
            return k(lambda z: visit(seen | {i}, z if i == j else x))
        return gate(seen, [branch(0, a), branch(1, b)])
    return visit(set(), (a, b)[j](identity))


def use(y, a, b):
    return y(a, b)


def zero(y, a, b):
    return scan(0, y, a, b)


def one(y, a, b):
    return scan(1, y, a, b)


def run(script, row, h, x):
    v, y, s = row

    def give(f):
        return lambda r, _: f(r("d"))

    def site(t, f, rest):
        return v(give(f), lambda p, q: t(
            y, lambda k: s(p, k)(k(rest)), lambda r: q(r("d"))))

    @cache
    def descend(i, f):
        if i == len(script):
            return f(x)
        return repeat(give(f), lambda p, q: site(script[i], p, descend(i + 1, q)))

    return descend(0, h)


def rebuild(v):
    def p(a, b):
        return v(lambda r, s: a, lambda u, w: u(b))

    def q(a, b):
        return v(lambda r, s: a, lambda u, w: w(b))

    def operator(c, m):
        return p(left(c, m), q(right(c, m), repeat(c, m)))

    def signal(a, b):
        return q(second(a, b), first(a, b))

    return operator, signal, lambda u, w: lambda z: q(w(z), u(z))


def main():
    cases = 0
    for n in range(1, 4):
        for script in product((use, zero, one), repeat=n):
            for i, row in enumerate(ROWS):
                for r in (row, rebuild(row[0])):
                    out = run(script, r, lambda x: "F" + x, "x")
                    count = 1
                    if i == 1:
                        count = 2 ** script.count(one)
                    if i == 2:
                        count = 2 ** script.count(zero)
                    expect = "d" if i == 3 else "F" * count + "x"
                    assert out == expect, (script, i, out, expect)
                    cases += 1
    print(f"{cases} evaluations with original or reconstructed supplies")


if __name__ == "__main__":
    main()
