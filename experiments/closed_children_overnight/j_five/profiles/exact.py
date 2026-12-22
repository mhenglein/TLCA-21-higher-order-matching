"""Independent stress test of the profile lemma (sec.1) and leastness, one callback of m binary slots.
Random nested before heads with guards; all profiles; fillings by b, omega and guard leaves."""

import random, sys
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions (omit -O).")
m = int(sys.argv[1])
N = int(sys.argv[2])
seed = int(sys.argv[3])
rnd = random.Random(seed)
B, HIT = "b", "hit"


class Rec:
    __slots__ = ("v", "fs")

    def __init__(s, v, fs):
        s.v = v
        s.fs = fs


def guard(body):
    pin = object()
    return HIT if body(pin) is pin else B


def erased(body):
    return B


L = lambda x, y: x
Rr = lambda x, y: y
D = lambda x, y: B
H = lambda x, y: HIT


# ---- random heads: AST
def gen_W(depth, nvars):
    opts = ["b"] + (["v"] * 2 if nvars else [])
    if depth > 0:
        opts += ["c"] * 3 + ["g"] * 2
    k = rnd.choice(opts)
    if k == "b":
        return ("b",)
    if k == "v":
        return ("v", rnd.randrange(nvars))
    if k == "g":
        return ("g", gen_W(depth - 1, nvars + 1))
    return ("c", tuple(gen_W(depth - 1, nvars + 2) for _ in range(m)))


def ev(W, env, c, g):
    t = W[0]
    if t == "b":
        return B
    if t == "v":
        return env[W[1]]
    if t == "g":
        return g(lambda p: ev(W[1], env + (p,), c, g))
    args = tuple((lambda A: (lambda x, y: ev(A, env + (x, y), c, g)))(A) for A in W[1])
    return c(*args)


def head(W, g):
    return lambda c: ev(W, (), c, g)


# ---- profiles and callbacks
def shapes(slots):
    yield None
    for s in slots:
        rest = tuple(shapes(tuple(a for a in slots if a != s)))
        for l, r in product(rest, repeat=2):
            yield (s, (l, r))


def holes(T, addr=(), used=()):
    if T is None:
        yield addr, used
        return
    s, (l, r) = T
    yield from holes(l, addr + (0,), used + (s,))
    yield from holes(r, addr + (1,), used + (s,))


def mk(T, leaf):  # leaf(addr, unused_slot_values) -> ground
    def c(*xs):
        def go(t, addr, used):
            if t is None:
                return leaf(addr, tuple(xs[s] for s in range(m) if s not in used))
            s, (l, r) = t
            return xs[s](go(l, addr + (0,), used | {s}), go(r, addr + (1,), used | {s}))

        return go(T, (), frozenset())

    return c


def open_result(u, T):
    r = u(mk(T, lambda a, fs: Rec(a, fs)))
    if r is HIT:
        return ("all",)
    if not isinstance(r, Rec):
        return ("none",)
    t = T
    path = {}
    for dd in r.v:
        s, ch = t
        path[s] = dd
        t = ch[dd]
    unused = [s for s in range(m) if s not in path]
    n1, n2 = object(), object()
    xi = [None] * m
    for s, dd in path.items():
        xi[s] = (L, Rr)[dd]
    for s, f in zip(unused, r.fs):
        q = f(n1, n2)
        xi[s] = L if q is n1 else Rr if q is n2 else D
    return ("hole", r.v, tuple(xi))


# inside tests over k ground-slot values (for guard leaves): trees with b/pin leaves
def inside_tests(k):
    yield lambda pin, xs: B
    yield lambda pin, xs: pin
    if k:
        sub = list(inside_tests(k - 1))
        for i in range(k):
            for a in sub:
                for d2 in sub:
                    yield (
                        lambda i, a, d2: lambda pin, xs: xs[i](
                            a(pin, xs[:i] + xs[i + 1 :]), d2(pin, xs[:i] + xs[i + 1 :])
                        )
                    )(i, a, d2)


LEAVES = {}


def leaves(k):
    if k not in LEAVES:
        ls = [lambda fs: B, lambda fs: HIT]
        tests = list(inside_tests(k))
        rnd2 = random.Random(k)
        rnd2.shuffle(tests)
        for t in tests[:12]:
            ls.append((lambda t: lambda fs: guard(lambda v: t(v, fs)))(t))
        LEAVES[k] = ls
    return LEAVES[k]


def fillings(T, count):
    hs = list(holes(T))
    for _ in range(count):
        choice = {a: rnd.choice(leaves(m - len(u))) for a, u in hs}
        yield mk(T, lambda a, fs, choice=choice: choice[a](fs))


BV = (D, H, L, Rr)
IV = (D, lambda x, y: "p", L, Rr)


def table(F):
    bt = tuple(F(*xs) is HIT for xs in product(BV, repeat=m))
    it = tuple(F(*xs) == "p" for xs in product(IV, repeat=m))
    return bt, it


def le(a, b2):
    return all((not x) or y for x, y in zip(a[0], b2[0])) and all(
        (not x) or y for x, y in zip(a[1], b2[1])
    )


stats = dict(heads=0, cases={"all": 0, "none": 0, "hole": 0}, checks=0)
profiles = list(shapes(tuple(range(m))))
for n in range(N):
    W = gen_W(rnd.choice((2, 3, 3, 4)), 0)
    u = head(W, guard)
    e = head(W, erased)
    stats["heads"] += 1
    for T in profiles:
        o = open_result(u, T)
        oe = open_result(e, T)
        stats["cases"][o[0]] += 1
        # dichotomy: e passes iff case 3, with same data
        assert (oe[0] == "hole") == (o[0] == "hole"), (W, T, o, oe)
        if o[0] == "hole":
            assert oe == o, (W, T)
        # least tuple
        if o[0] == "hole":
            v, xi = o[1], o[2]
            path = set()
            t = T
            for dd in v:
                path.add(t[0])
                t = t[1][dd]
            req = [(s, xi[s]) for s in range(m) if s not in path and xi[s] is not D]

            def Gleaf(a, fs, v=v, req=req):
                if a != v:
                    return B
                unused = [s for s in range(m) if s not in path]

                def body(z):
                    cur = z
                    for s, dirn in req:
                        f = fs[unused.index(s)]
                        cur = f(cur, B) if dirn is L else f(B, cur)
                    return cur

                return guard(body)

            G = mk(T, Gleaf)
        elif o[0] == "all":
            G = mk(T, lambda a, fs: B)
        else:
            G = None
        if G is not None:
            assert u(G) is HIT, (W, T)
            tg = table(G)
        for F in fillings(T, 25):
            stats["checks"] += 1
            hit = u(F) is HIT
            if o[0] == "all":
                assert hit
            elif o[0] == "none":
                assert not hit, (W, T)
            else:
                assert hit == (F(*o[2]) is HIT), (W, T, o)
            if hit:
                assert le(tg, table(F)), (W, T)
print(stats)
