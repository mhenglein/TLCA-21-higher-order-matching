#!/usr/bin/env python3
"""Finite tests of repeated specialization at order six, independent of Lean.

Use explicit capture-free beta steps for the syntax changes. Also evaluate
each run in Python closures. Every cut and beta step must lower the price.
"""
from collections import Counter
from functools import lru_cache
from itertools import count


O = "o"
U = (O, O)
R = (U, O)
K = (R, (R, O))
A = (K, O)
PARAM = {"H": A, "F": U, "Z": O}
TYPES = dict(PARAM, f=U, x=O, spare=O)
FRESH = count()


def app(f, *args):
    for x in args:
        f = ("app", f, x)
    return f


def lam(x, a, t):
    return ("lam", x, a, t)


def need(ok, context):
    if not ok:
        raise AssertionError(context)


def typ(t, env):
    if isinstance(t, str):
        return env[t]
    if t[0] == "lam":
        return t[2], typ(t[3], {**env, t[1]: t[2]})
    domain, result = typ(t[1], env)
    need(typ(t[2], env) == domain, t)
    return result


def names(t):
    if isinstance(t, str):
        return {t}
    if t[0] == "lam":
        return names(t[3]) - {t[1]}
    return names(t[1]) | names(t[2])


def subst(t, x, v):
    if isinstance(t, str):
        return v if t == x else t
    if t[0] == "lam":
        _, y, a, b = t
        if y == x:
            return t
        if y in names(v):
            fresh = "fresh" + str(next(FRESH))
            b, y = subst(b, y, fresh), fresh
        return lam(y, a, subst(b, x, v))
    return app(subst(t[1], x, v), subst(t[2], x, v))


def step(t):
    if isinstance(t, str):
        return None
    if t[0] == "lam":
        b = step(t[3])
        return lam(t[1], t[2], b) if b is not None else None
    _, f, s = t
    if not isinstance(f, str) and f[0] == "lam":
        return subst(f[3], f[1], s)
    g = step(f)
    if g is not None:
        return app(g, s)
    u = step(s)
    return app(f, u) if u is not None else None


def normal(t, check=None):
    for _ in range(20000):
        u = step(t)
        if u is None:
            return t
        if check:
            check(t, u)
        t = u
    raise RuntimeError("UNKNOWN, beta test exceeded its limit")


def size(t):
    if isinstance(t, str):
        return 1
    if t[0] == "lam":
        return 1 + size(t[3])
    return 1 + size(t[1]) + size(t[2])


def bodies(depth, r=(), z=()):
    yield "Z"
    yield "spare"
    yield from z
    if depth == 0:
        return
    for t in bodies(depth-1, r, z):
        yield app("F", t)
    p, q = "p" + str(depth), "q" + str(depth)
    for t in bodies(depth-1, (*r, p, q), z):
        yield app("H", lam(p, R, lam(q, R, t)))
    x = "z" + str(depth)
    for t in bodies(depth-1, r, (*z, x)):
        for f in r:
            yield app(f, lam(x, O, t))


def supplies():
    # k can call its client a second time inside an abstraction over u.
    k = lambda p, q: app("k", lam("u", U, p), lam("v", U, q))
    u = lambda x: app("u", x)
    v = lambda x: app("v", x)
    f = lambda x: app("f", x)
    x = "x"
    again = app("k", lam("v", U, u(v(x))), lam("v", U, u(x)))
    for term in [k(u(x), x), k(u(u(x)), f(x)), k(f(again), x), k(again, v(x)),
                 k(u(again), v(f(x))), k(f(u(x)), v(v(x)))]:
        yield {"H": lam("k", K, term), "F": "f", "Z": "x"}


def close(t):
    return subst(subst(t, "f", lam("ignored", O, "spare")), "x", "spare")


def substitute_sites(t, act):
    ids = count()
    def walk(b):
        if isinstance(b, str):
            return act(next(ids), b) if b in PARAM else b
        if b[0] == "lam":
            return lam(b[1], b[2], walk(b[3]))
        return app(walk(b[1]), walk(b[2]))
    return walk(t)


def labelled(s, i):
    return subst(subst(s, "f", "f:" + str(i)), "x", "x:" + str(i))


def reference(t, values):
    marked = substitute_sites(t, lambda i, name: labelled(values[name], i))
    b = normal(marked)
    word, tags = [], []
    while not isinstance(b, str):
        _, f, b = b
        need(isinstance(f, str) and f.startswith("f:"), f)
        word.append("f")
        tags.append(int(f[2:]))
    if b == "spare":
        word.append("!")
    else:
        need(b.startswith("x:"), b)
        word.append("x")
        tags.append(int(b[2:]))
    return "".join(word), set(tags)


def execute(t, env):
    if isinstance(t, str):
        return env[t]
    if t[0] == "lam":
        return lambda v: execute(t[3], {**env, t[1]: v})
    return execute(t[1], env)(execute(t[2], env))


def read(a, x):
    return x if a == O else read(a[1], x(make(a[0], 0)))


def make(a, n):
    return n if a == O else lambda x: make(a[1], n + read(a[0], x))


def plus(a, n, x):
    return n + x if a == O else lambda y: plus(a[1], n, x(y))


def price(t, env):
    if isinstance(t, str):
        return env[t]
    if t[0] == "lam":
        _, x, a, b = t
        c = typ(b, {**{k: v[0] for k, v in env.items()}, x: a})
        def apply(y):
            _, result = price(b, {**env, x: (a, y)})
            return plus(c, 1 + read(a, y), result)
        return (a, c), apply
    (_, c), f = price(t[1], env)
    return c, f(price(t[2], env)[1])


def run(t, values, costs, stats):
    ext = {"spare": "!", "f": lambda x: "f" + x, "x": "x"}
    env = {**ext, **{k: execute(b, ext) for k, b in values.items()}}
    @lru_cache(maxsize=128)
    def weight(b):
        return price(b, costs)[1]
    def drop(b, u):
        stats["beta steps"] += 1
        need(typ(u, TYPES) == O and weight(b) > weight(u), (b, u))
        if size(u) > size(b):
            stats["beta growth"] += 1

    expected = execute(t, env)
    stats["runs"] += 1
    stats["Church one"] += int(expected == "fx")
    for _ in range(100):
        word, keep = reference(t, values)
        need(word == expected == execute(t, env) and len(keep) <= len(word), (t, word, keep))
        sites = []
        substitute_sites(t, lambda i, y: sites.append(y) or y)
        unused = set(range(len(sites))) - keep
        stats["simultaneous cuts tested"] += 1
        cut = substitute_sites(t, lambda i, y: y if i in keep else close(values[y]))
        need(weight(t) >= len(unused) + weight(cut) and execute(cut, env) == word, cut)
        if not unused:
            need(len(sites) <= len(word), t)
            return
        first = min(unused)
        if sites[first] == "H":
            erase = substitute_sites(t, lambda i, y: lam("ignored", K, "spare") if i == first else y)
            stats["erasing H failed"] += int(execute(erase, env) != word)
        u = substitute_sites(t, lambda i, y: close(values[y]) if i == first else y)
        need(weight(t) > weight(u), (t, u))
        v = normal(u, drop)
        stats["single cuts"] += 1
        stats["growth after normalization"] += int(size(v) > size(t))
        t = v
    raise RuntimeError("UNKNOWN, too many single cuts")


def main():
    stats = Counter()
    ts = list(bodies(4))
    stats["bodies"] = len(ts)
    for values in supplies():
        stats["supplies"] += 1
        costs = {"spare": (O, 0)}
        for k, v in values.items():
            need(typ(v, TYPES) == PARAM[k], k)
            a, w = price(close(v), {"spare": (O, 0)})
            costs[k] = a, plus(a, 1, w)
        for t in ts:
            need(typ(t, TYPES) == O and step(t) is None, t)
            run(t, values, costs, stats)
    for k in ["Church one", "beta growth", "growth after normalization", "erasing H failed"]:
        need(stats[k] > 0, (k, stats))
    for k in sorted(stats):
        print(k, stats[k])


if __name__ == "__main__":
    main()
