"""Before-level probe outcomes for the sec.4 strict family (independent evaluator)."""

import sys
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions (omit -O).")
from collections import Counter

m = int(sys.argv[1])
B, HIT = "b", "hit"


def guard(body):
    pin = object()
    return HIT if body(pin) is pin else B


L = lambda x, y: x
Rr = lambda x, y: y
D = lambda x, y: B


def K(z):
    return lambda x, y: z


H = K(HIT)


def d(j):
    return [L if t == j else D for t in range(m)]


def ev_vec(i, c, inner_mod=None):
    if i == 0:
        return d(0)
    v = []
    for j in range(m):
        if j <= i:
            inner = d(j)
            if inner_mod and j == 0:
                inner = inner_mod(c, inner)
            v.append(K(c(*inner)))
        else:
            v.append(D)
    return v


def u(i):
    def f(c):
        if i < m - 1:
            v = ev_vec(i, c)
            v[i + 1] = H
            return c(*v)

        def mod(c, inner):
            inner = list(inner)
            inner[1] = K(guard(lambda p: c(*([L, Rr, K(p)] + [D] * (m - 3)))))
            return inner

        return c(*ev_vec(i, c, mod))

    return f


def e(i):
    return lambda c: c(*ev_vec(i, c))


U = [u(i) for i in range(m)]
E = [e(i) for i in range(m)]


def shapes(slots):
    yield None
    for s in slots:
        rest = tuple(shapes(tuple(a for a in slots if a != s)))
        for l, r in product(rest, repeat=2):
            yield (s, (l, r))


def callback(T, names):
    def c(*xs):
        def ev(t, addr):
            if t is None:
                return names.setdefault(addr, object())
            s, (l, r) = t
            return xs[s](ev(l, addr + (0,)), ev(r, addr + (1,)))

        return ev(T, ())

    return c


pat = Counter()
for T in shapes(tuple(range(m))):
    names = {}
    c = callback(T, names)
    out = []
    for f in U:
        r = f(c)
        out.append("a" if r is HIT else "b" if r is B else r)
    # passing rows must return the same name
    dk = []
    for f in E:
        r = f(c)
        dk.append("b" if r is B else r)
    for i, x in enumerate(out):
        if x not in ("a", "b"):
            assert all(y is x for y in out[i:]), (T,)
    for i, (x, y) in enumerate(zip(out, dk)):
        assert (y == "b" and x in ("a", "b")) or y is x
    pat["".join(x if x in ("a", "b") else "P" for x in out)] += 1
for i in range(m):
    useful = {k[i:] for k in pat if k[i] == "a" and "b" not in k[i:]}
    assert useful == {"a" + "P" * (m - i - 1)}
    print("suffix", i + 1, "useful", sorted(useful))
assert U[m - 1](lambda *xs: xs[0](xs[1](B, xs[2](B, B)), B)) is HIT
print(dict(pat))
