"""Independent check of oc-profile sec.4 strict family: canonical data of dark heads at all profiles."""

import sys
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions (omit -O).")
from functools import lru_cache

m = int(sys.argv[1])
B = "b"


class Rec:
    def __init__(s, v, fs):
        s.v = v
        s.fs = fs


def L(x, y):
    return x


def Rr(x, y):
    return y


D = lambda x, y: B


def K(z):
    return lambda x, y: z


def app(c, vec):
    return c(*vec)


def d(j):
    return tuple(L if t == j else D for t in range(m))


def e(i):
    if i == 0:
        return lambda c: app(c, d(0))
    return lambda c: app(c, tuple(K(app(c, d(j))) if j <= i else D for j in range(m)))


E = [e(i) for i in range(m)]


def shapes(slots):
    yield None
    for s in slots:
        rest = tuple(shapes(tuple(a for a in slots if a != s)))
        for l, r in product(rest, repeat=2):
            yield (s, (l, r))


def callback(T):
    def c(*xs):
        def ev(t, addr, used):
            if t is None:
                return Rec(addr, tuple(xs[s] for s in range(m) if s not in used))
            s, (l, r) = t
            return xs[s](ev(l, addr + (0,), used | {s}), ev(r, addr + (1,), used | {s}))

        return ev(T, (), frozenset())

    return c


def canon(T, ei):
    res = ei(callback(T))
    if not isinstance(res, Rec):
        return None
    # path slots
    t = T
    path = {}
    for dirn in res.v:
        s, ch = t
        path[s] = dirn
        t = ch[dirn]
    unused = [s for s in range(m) if s not in path]
    n1, n2 = object(), object()
    xi = [None] * m
    for s, dirn in path.items():
        xi[s] = "LR"[dirn]
    for s, f in zip(unused, res.fs):
        r = f(n1, n2)
        xi[s] = "L" if r is n1 else "R" if r is n2 else "D"
    return (res.v, tuple(xi))


cnt = 0
bad = 0
npass = [0] * m
for T in shapes(tuple(range(m))):
    cnt += 1
    data = [canon(T, ei) for ei in E]
    for i, x in enumerate(data):
        if x:
            npass[i] += 1
    # inside monotone: passing persists to same leaf
    for i in range(m - 1):
        if data[i] is not None:
            assert data[i + 1] is not None and data[i + 1][0] == data[i][0], (T, data)
    # prefix condition: for prefixes 1..i (i<m), passing rows' tuples have a greatest
    for i in range(1, m):
        tups = [x[1] for x in data[:i] if x]
        if not tups:
            continue

        def le(a, b2):
            return all(p == "D" or p == q for p, q in zip(a, b2))

        if not any(all(le(t, g2) for t in tups) for g2 in tups):
            bad += 1
            print("prefix fails", T, data[:i])
print("m", m, "profiles", cnt, "passing counts", npass, "prefix failures", bad)

assert bad == 0
