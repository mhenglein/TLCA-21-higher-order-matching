"""Local equivalence of sec.3 on actual random heads (not synthetic tuples)."""

import random, sys, runpy
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions (omit -O).")
m = int(sys.argv[1])
NH = int(sys.argv[2])
seed = int(sys.argv[3])
TRIALS = int(sys.argv[4])
sys.argv = ["exact.py", str(m), "0", str(seed)]
X = runpy.run_path("exact.py")
rnd = random.Random(seed + 7)
B, HIT = X["B"], X["HIT"]
L, Rr, D, H = X["L"], X["Rr"], X["D"], X["H"]
shapes, open_result, mk, fillings, head = (
    X["shapes"],
    X["open_result"],
    X["mk"],
    X["fillings"],
    X["head"],
)
X["rnd"].seed(seed)
gen_W, guard, erased = X["gen_W"], X["guard"], X["erased"]
profiles = list(shapes(tuple(range(m))))
insides = list(X["inside_tests"](m))


def itable(e):
    return tuple(e(lambda *xs, t=t: t("p", xs)) == "p" for t in insides)


heads = []
for n in range(NH):
    W = gen_W(rnd.choice((2, 3, 3, 4)), 0)
    u = head(W, guard)
    e = head(W, erased)
    data = {T: open_result(u, T) for T in profiles}
    heads.append((W, u, e, itable(e), data))
# known inside-only columns: A of oc-profile sec.4 (as ASTs); v indices: slot args of outermost c are env 0,1
A1 = ("c", (("v", 0), ("b",)))  # c(L,D) as lam x y. x  , lam x y. b
A2 = ("c", (("c", (("v", 2), ("b",))), ("v", 1)))  # c(K(c(L,D)),R)
A3 = ("c", (("c", (("v", 2), ("g", ("v", 4)))), ("v", 1)))  # c(K(c(L,H)),R)
for W in (A1, A2, A3):
    u = head(W, guard)
    e = head(W, erased)
    heads.append((W, u, e, itable(e), {T: open_result(u, T) for T in profiles}))
NH = len(heads)


def leq(a, b2):
    return all((not x) or y for x, y in zip(a, b2))


def extends(t, u):
    return t is None or (
        u is not None
        and t[0] == u[0]
        and all(extends(x, y) for x, y in zip(t[1], u[1]))
    )


def follow(T, rho):
    while T is not None:
        s, ch = T
        f = rho[s]
        if f is L:
            T = ch[0]
        elif f is Rr:
            T = ch[1]
        else:
            return "miss"
    return None


def addr_follow(T, rho):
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


def scan(rows):
    (T1, o1) = rows[0]
    rho = list(o1[2])
    for T, o in rows[1:]:
        w = addr_follow(T, rho)
        if w == "miss":
            return True
        if o[0] != "hole" or o[1] != w:
            return False
        if any(a is not D and b2 is not D and a is not b2 for a, b2 in zip(rho, o[2])):
            return False
        rho = [a if a is not D else b2 for a, b2 in zip(rho, o[2])]
    return True


def least(T, o):
    if o[0] == "all":
        return mk(T, lambda a, fs: B)
    v, xi = o[1], o[2]
    path = set()
    t = T
    for dd in v:
        path.add(t[0])
        t = t[1][dd]
    unused = [s for s in range(m) if s not in path]
    req = [(s, xi[s]) for s in unused if xi[s] is not D]

    def leaf(a, fs):
        if a != v:
            return B

        def body(z):
            cur = z
            for s, dirn in req:
                f = fs[unused.index(s)]
                cur = f(cur, B) if dirn is L else f(B, cur)
            return cur

        return guard(body)

    return mk(T, leaf)


VALS = (H, D, L, Rr)


def inv(col):
    return (D in col or (col[0] in (L, Rr) and len(set(col)) == 1)) and all(
        a in (H, D) or a is b2 for a, b2 in zip(col, col[1:])
    )


def exists_common(Fs, n):
    cols = [c for c in product(VALS, repeat=n) if inv(c)]
    for choice in product(cols, repeat=m):
        if all(Fs[i](*[choice[s][i] for s in range(m)]) is HIT for i in range(n)):
            return True
    return False


A = heads[-3:]
print("A inside order:", leq(A[0][3], A[1][3]), leq(A[1][3], A[2][3]))
stats = dict(chains=0, acc=0, rej=0, suff=0)
n = 3
for trial in range(TRIALS):
    # random inside chain of heads
    idx = (
        rnd.sample(range(NH), n)
        if trial % 3
        else sorted(
            rnd.choice(
                [
                    (NH - 3, NH - 2, NH - 1),
                    (NH - 3, NH - 2, NH - 2),
                    (NH - 3, NH - 3, NH - 1),
                ]
            )
        )
    )
    hs = sorted((heads[i] for i in idx), key=lambda h: sum(h[3]))
    if not all(leq(hs[i][3], hs[i + 1][3]) for i in range(n - 1)):
        continue
    # random profile chain with local success and first pass
    T = [rnd.choice(profiles)]
    while len(T) < n:
        cand = [u for u in profiles if extends(T[-1], u)]
        T.append(rnd.choice(cand))
    os = [h[4][t] for h, t in zip(hs, T)]
    if any(o[0] == "none" for o in os) or os[0][0] != "hole":
        continue
    stats["chains"] += 1
    acc = scan(list(zip(T, os)))
    G = [least(t, o) for t, o in zip(T, os)]
    nec = exists_common(G, n)
    assert nec == acc, (acc, [h[0] for h in hs], T)
    if acc:
        stats["acc"] += 1
        for _ in range(4):
            Fs = []
            nontriv = False
            for h, t, g0 in zip(hs, T, G):
                ok = [F for F in fillings(t, 60) if h[1](F) is HIT]
                if ok:
                    nontriv = True
                Fs.append(rnd.choice(ok) if ok else g0)
            stats["nontriv"] = stats.get("nontriv", 0) + nontriv
            if not exists_common(Fs, n):
                print("FAIL heads", [h[0] for h in hs])
                print("T", T)
                print("os", [(o[0], o[1:]) for o in os])
                print("succ", [h[1](F) is HIT for h, F in zip(hs, Fs)])
                print("Fs tables", [X["table"](F)[0] for F in Fs])
                print("G tables", [X["table"](g0)[0] for g0 in G])
                raise SystemExit(1)
            stats["suff"] += 1
    else:
        stats["rej"] += 1
print(stats)
