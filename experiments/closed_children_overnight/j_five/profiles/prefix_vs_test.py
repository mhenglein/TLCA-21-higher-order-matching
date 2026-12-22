"""Is the uniform scan strictly weaker than the sec.4 prefix condition? m=2, rows c(L,D), c(K(c(L,D)),R), c(L,R)."""

import sys, runpy
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions (omit -O).")
sys.argv = ["exact.py", "2", "0", "0"]
X = runpy.run_path("exact.py")
B, L, Rr, D = X["B"], X["L"], X["Rr"], X["D"]
shapes, open_result, head, erased = (
    X["shapes"],
    X["open_result"],
    X["head"],
    X["erased"],
)
m = 2
rows = [
    ("c", (("v", 0), ("b",))),
    ("c", (("c", (("v", 2), ("b",))), ("v", 1))),
    ("c", (("v", 0), ("v", 1))),
]
E = [head(W, erased) for W in rows]
profiles = list(shapes((0, 1)))
insides = list(X["inside_tests"](2))
tab = [tuple(e(lambda *xs, t=t: t("p", xs)) == "p" for t in insides) for e in E]
leq = lambda a, b2: all((not x) or y for x, y in zip(a, b2))
print(
    "inside order 1<=2<=3:",
    leq(tab[0], tab[1]),
    leq(tab[1], tab[2]),
    "strict:",
    tab[0] != tab[1],
    tab[1] != tab[2],
)
data = [{T: open_result(e, T) for T in profiles} for e in E]
nm = lambda f: "L" if f is L else "R" if f is Rr else "D"
assert (
    leq(tab[0], tab[1])
    and leq(tab[1], tab[2])
    and tab[0] != tab[1]
    and tab[1] != tab[2]
)
violations = []
# prefix condition
le = lambda a, b2: all(x is D or x is y for x, y in zip(a, b2))
for T in profiles:
    for i in (1, 2):
        ts = [d[T][2] for d in data[:i] if d[T][0] == "hole"]
        if ts and not any(all(le(t, g) for t in ts) for g in ts):
            violations.append((T, i))
            print(
                "prefix condition fails at",
                T,
                "prefix",
                i,
                [[nm(f) for f in t] for t in ts],
            )


def extends(t, u):
    return t is None or (
        u is not None
        and t[0] == u[0]
        and all(extends(x, y) for x, y in zip(t[1], u[1]))
    )


def afollow(T, rho):
    a = ()
    while T is not None:
        s, ch = T
        f = rho[s]
        if f is L:
            a += (0,)
            T = ch[0]
        elif f is Rr:
            a += (1,)
            T = ch[1]
        else:
            return "miss"
    return a


def scan(seq):
    rho = list(seq[0][1][2])
    for T, o in seq[1:]:
        w = afollow(T, rho)
        if w == "miss":
            return True
        if o[0] != "hole" or o[1] != w:
            return False
        if any(a is not D and b2 is not D and a is not b2 for a, b2 in zip(rho, o[2])):
            return False
        rho = [a if a is not D else b2 for a, b2 in zip(rho, o[2])]
    return True


tot = rej = 0
for start in range(3):

    def chains(pre, n):
        if len(pre) == n:
            yield pre
            return
        for u in profiles if not pre else [u for u in profiles if extends(pre[-1], u)]:
            yield from chains(pre + (u,), n)

    for ch in chains((), 3 - start):
        ds = [data[start + i][T] for i, T in enumerate(ch)]
        if ds[0][0] != "hole":
            continue
        tot += 1
        if not scan(list(zip(ch, ds))):
            rej += 1
            print("reject", start, ch)
print("uniform scan: chains with first pass", tot, "rejected", rej)

assert (None, 2) in violations and rej == 0 and tot == 69
