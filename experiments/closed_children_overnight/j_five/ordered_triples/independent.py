r"""Independent checks of the word and guard calculations in ordered.md.

Ground values: 'b' miss, 'p' inside hit, 'w' before hit (omega), 'G' failed guard,
fresh objects for bound ground variables.  Unary values: Python callables.
"""

import itertools, sys

I = lambda t: t
D = lambda t: "b"


def K(v):
    return lambda t: v


def g_before(f):
    fresh = object()
    return "w" if f(fresh) is fresh else "G"


def g_erased(f):
    return "b"


def hit(v, mode):
    return v == ("w" if mode == "before" else "p")


# ---------- words -------------------------------------------------------------
# a word: (tuple_of_symbols, terminal); terminal 'b' | 'p' | ('guard', tuple_of_symbols)
def run_word(word, env, g):
    syms, term = word
    if term == "b" or term == "p":
        t = term
    else:
        inner = term[1]

        def body(z):
            v = z
            for s in reversed(inner):
                v = env[s](v)
            return v

        t = g(body)
    for s in reversed(syms):
        t = env[s](t)
    return t


def as_c(word, oldenv, slots, g):
    def c(*fs):
        env = dict(oldenv)
        env.update(zip(slots, fs))
        return run_word(word, env, g)

    return c


# symbolic dark evaluation: letters build nested tuples; reduce by first occurrence
def symletter(x):
    return lambda t: ("L", x, t)


def flatten(t):
    out = []
    while isinstance(t, tuple) and t and t[0] == "L":
        out.append(t[1])
        t = t[2]
    return out, t


def reduce_first(lst):
    seen, out = set(), []
    for x in lst:
        if x not in seen:
            seen.add(x)
            out.append(x)
    return out


def a_of(colseq):
    """least r>=0 with colour sequence (neutrals removed) in X*Y*X*... with r factors"""
    s = [c for c in colseq if c in "XY"]
    if not s:
        return 0
    runs = 1 + sum(1 for i in range(1, len(s)) if s[i] != s[i - 1])
    return runs + (1 if s[0] == "Y" else 0)


# ---------- operations ----------------------------------------------------------
def C_ops(row, g):
    if row == 1:
        return lambda l, m, r: g(lambda z: l(r(z)))
    if row == 2:
        return lambda l, m, r: g(lambda z: m(z))
    return lambda l, m, r: l(m(r("b")))


def V_parts(c, f1, f2, f3, f4):
    tau = lambda z: f2(f4(z))
    B = c(f1, D, f3)
    E = c(D, tau, D)
    VX = c(f1, K(E), f3)
    VY = c(K(B), tau, K(B))
    Z = f1(c(I, K(f2(c(I, I, K(f3(f4("b")))))), f3))
    VS = c(K(Z), K(E), K(B))
    return VX, VY, VS, B, E


def V_row(row, bar):
    idx = {1: 0, 2: 1, 3: 2}[row]
    if bar and row in (1, 2):
        idx = 1 - idx

    def VXl(c, f1, f2, f3, f4):
        tau = lambda z: f2(f4(z))
        E = c(D, tau, D)
        return c(f1, K(E), f3)

    def VYl(c, f1, f2, f3, f4):
        tau = lambda z: f2(f4(z))
        B = c(f1, D, f3)
        return c(K(B), tau, K(B))

    def VSl(c, *f):
        return V_parts(c, *f)[2]

    return [VXl, VYl, VSl][idx]


def make_A(n, sharp, tied, g):
    # X-positions: first parity odd (1-based); sharp: even
    def isX(i):  # i is 1-based
        return (i % 2 == 0) if sharp else (i % 2 == 1)

    def cuv(c, u, v):
        return c(*[u if isX(i) else v for i in range(1, n + 1)])

    def H(c):
        def Q(i, z):
            if i == n + 1:
                return z
            return c(*([I] * (i - 1) + [K(Q(i + 1, z))] + [D] * (n - i)))

        return g(lambda z: Q(1, z))

    def A1(c):
        if tied:
            return cuv(c, I, K(cuv(c, D, I)))
        return cuv(c, I, D)

    def A2(c):
        return cuv(c, K(cuv(c, I, D)), I)

    def A3(c):
        return cuv(c, K(cuv(c, I, K(H(c)))), I)

    return A1, A2, A3, H, isX


# ---------- enumeration helpers ---------------------------------------------------
def reduced_words(alphabet, maxlen):
    for L in range(0, maxlen + 1):
        for perm in itertools.permutations(alphabet, L):
            yield perm


fails = []


def check(cond, msg):
    if not cond:
        fails.append(msg)
        if len(fails) < 20:
            print("FAIL", msg)


# ---------- T1: guard H order test -------------------------------------------------
def T1():
    cnt = 0
    for n in (3, 4, 5):
        slots = ["v%d" % i for i in range(1, n + 1)]
        for sharp in (False, True):
            _, _, _, H, _ = make_A(n, sharp, False, g_before)
            for w in reduced_words(slots, n):
                c = as_c((w, "b"), {}, slots, g_before)
                expect = list(w) == slots
                check((H(c) == "w") == expect, f"T1 n={n} w={w}")
                cnt += 1
    print("T1 guard order words", cnt)


# ---------- T2: inside orders of operations ---------------------------------------
def leq(x, y):  # inside ground order b <= p
    return x == y or x == "b"


def T2():
    cnt = 0
    for n in (3, 4, 5):
        slots = ["v%d" % i for i in range(1, n + 1)]
        for sharp in (False, True):
            A1s, A2, A3, H, _ = make_A(n, sharp, False, g_erased)
            A1t, _, _, _, _ = make_A(n, sharp, True, g_erased)
            strict12 = False
            for w in reduced_words(slots, n):
                for term in ("b", "p"):
                    c = as_c((w, term), {}, slots, g_erased)
                    a1, a1t, a2, a3 = A1s(c), A1t(c), A2(c), A3(c)
                    check(leq(a1, a2), f"T2 A1<=A2 n={n} sharp={sharp} w={w}{term}")
                    check(a1t == a2, f"T2 A1tied==A2 n={n} sharp={sharp} w={w}{term}")
                    check(a3 == a2, f"T2 A3^-==A2 n={n} sharp={sharp}")
                    if a1 != a2:
                        strict12 = True
                    cnt += 1
            check(strict12, f"T2 strict A1<A2 n={n} sharp={sharp}")
    # V orders, all words over alpha,beta,gamma, f in {I,D,Kp}
    vals = [I, D, K("p")]
    strict = 0
    for w in reduced_words(["al", "be", "ga"], 3):
        for term in ("b", "p"):
            c = as_c((w, term), {}, ["al", "be", "ga"], g_erased)
            for fs in itertools.product(vals, repeat=4):
                VX, VY, VS, _, _ = V_parts(c, *fs)
                check(VX == VY, f"T2 VX==VY {w}")
                check(leq(VY, VS), f"T2 VY<=VS {w}")
                if VY != VS:
                    strict += 1
                cnt += 1
    # C orders: erased C1,C2 = b; C3 above
    for fs in itertools.product(vals, repeat=3):
        check(
            C_ops(1, g_erased)(*fs) == "b" and C_ops(2, g_erased)(*fs) == "b",
            "T2 C erased",
        )
    print("T2 inside comparisons", cnt, "V strict", strict)


# ---------- T3/T4: A-case word step and guard impossibility -----------------------
def T3T4():
    cnt = 0
    guard_cases = 0
    olds = ["o1", "o2"]
    for n in (3, 4):
        slots = ["v%d" % i for i in range(1, n + 1)]
        for sharp in (False, True):
            A1, A2, A3, _, isX = make_A(n, sharp, False, g_erased)
            H = make_A(n, sharp, False, g_before)[3]
            for w in reduced_words(olds + slots, n + 2):
                # symbolic last word: A3 erased == A2 on symbolic word
                def csym(*fs, w=w):
                    env = {o: symletter(o) for o in olds}
                    env.update(zip(slots, fs))
                    return run_word((w, "b"), env, g_erased)

                res, term = flatten(A2(csym))
                res = reduce_first(res)
                oldw = [x for x in w if x in olds]
                # subsequence check
                it = iter(oldw)
                check(
                    all(x in it for x in res),
                    f"T3 subsequence n={n} sharp={sharp} w={w} res={res}",
                )
                check(all(x in olds for x in res), f"T3 slots leaked n={n} w={w}")
                cnt += 1
                # guard: does H(c) hit (before) for some before assignment of old letters?
                hitany = False
                for vals in itertools.product([I, D, K("w")], repeat=len(olds)):
                    oldenv = dict(zip(olds, vals))
                    c = as_c((w, "b"), oldenv, slots, g_before)
                    if H(c) == "w":
                        hitany = True
                        break
                if hitany:
                    guard_cases += 1
                    # colouring cases for child: (X,X): Y-positions absent; (Y,Y): X absent; (X,Y): X/Y colours
                    for case in ("XX", "YY", "XY"):
                        cols = []
                        ok_noabsent = True
                        for x in w:
                            if x in olds:
                                cols.append("N")
                                continue
                            i = int(x[1:])
                            xpos = isX(i)
                            if case == "XX":
                                if not xpos:
                                    ok_noabsent = False
                                cols.append("N")
                            elif case == "YY":
                                if xpos:
                                    ok_noabsent = False
                                cols.append("N")
                            else:
                                cols.append("X" if xpos else "Y")
                        if not ok_noabsent:
                            continue  # child word may not contain absent letter
                        a = a_of(cols)
                        need = n + 1 if sharp else n
                        # first parity bound uses runs: runs = a or a-1
                        s = [c_ for c_ in cols if c_ in "XY"]
                        runs = (
                            (1 + sum(1 for i in range(1, len(s)) if s[i] != s[i - 1]))
                            if s
                            else 0
                        )
                        if sharp:
                            check(
                                a >= n + 1,
                                f"T4 sharp guard with a={a} n={n} w={w} case={case}",
                            )
                        else:
                            check(
                                runs >= n,
                                f"T4 guard with runs={runs} n={n} w={w} case={case}",
                            )
    print("T3 A-word steps", cnt, "T4 guard-hit words", guard_cases)


# ---------- T5: V main-case replay (choices 1,2,3) and a-bounds ---------------------
def T5():
    # old letters with colours; a = trial using V_X, bp = trial using V_Y
    big = len(sys.argv) > 2 and sys.argv[2] == "big"
    olds = (
        {"x1": "X", "x2": "X", "y1": "Y", "y2": "Y", "n1": "N"}
        if big
        else {"x1": "X", "y1": "Y", "n1": "N"}
    )
    letters = list(olds)
    cnt = 0
    extra = 0
    sidewords = (
        [()]
        + [(l,) for l in letters]
        + ([] if big else [(l, m) for l in letters for m in letters if l != m])
    )
    for acol, bcol in (("X", "Y"), ("Y", "X")):
        avail_a = [l for l in letters if olds[l] in (acol, "N")]
        avail_b = [l for l in letters if olds[l] in (bcol, "N")]
        sw_a = [s for s in sidewords if all(x in avail_a for x in s)]
        sw_b = [s for s in sidewords if all(x in avail_b for x in s)]
        for choice in (1, 2, 3):
            # slot colours
            if choice == 1:
                slotcol = {"al": None, "be": "absent", "ga": None}
            elif choice == 2:
                slotcol = {"al": "absent", "be": None, "ga": "absent"}
            else:
                slotcol = {"al": acol, "be": bcol, "ga": acol}
            alph = letters + [s for s in ("al", "be", "ga") if slotcol[s] != "absent"]
            for w in reduced_words(alph, 4 if big else 5):
                # side words: used slots need identity on the relevant trial(s)
                if choice == 3:
                    F1 = sw_a if "al" in w else [("n1",)]
                    F3 = sw_a if "ga" in w else [("n1",)]
                    F2 = sw_b if "be" in w else [("n1",)]
                    F4 = sw_b if "be" in w else [("n1",)]
                    combos = itertools.product(F1, F2, F3, F4)
                    colmap = {"al": acol, "ga": acol, "be": bcol}
                elif choice == 1:
                    # alpha,gamma: value f1,f3 on both trials; colour from availability
                    opts = [(sw, col) for sw, col in ((sw_a, acol), (sw_b, bcol))]
                    combos = []
                    for s1, c1 in ((s, c) for sw, c in opts for s in sw):
                        for s3, c3 in ((s, c) for sw, c in opts for s in sw):
                            combos.append((s1, ("n1",), s3, ("n1",), c1, c3))
                elif choice == 2:
                    combos = []
                    for sw, col in ((sw_a, acol), (sw_b, bcol)):
                        for s2 in sw:
                            for s4 in sw:
                                combos.append((("n1",), s2, ("n1",), s4, col))
                for combo in combos:
                    f1w, f2w, f3w, f4w = combo[:4]
                    if choice == 1:
                        colmap = {"al": combo[4], "ga": combo[5]}
                    elif choice == 2:
                        colmap = {"be": combo[4]}

                    def side(sw):
                        def f(t, sw=sw):
                            for s in reversed(sw):
                                t = symletter(s)(t)
                            return t

                        return f

                    fs = [side(f1w), side(f2w), side(f3w), side(f4w)]

                    def csym(*sl, w=w):
                        env = {o: symletter(o) for o in letters}
                        env.update(zip(["al", "be", "ga"], sl))
                        return run_word((w, "b"), env, g_erased)

                    _, _, VS, _, _ = V_parts(csym, *fs)
                    res, term = flatten(VS)
                    res = reduce_first(res)
                    cols_res = [olds[x] for x in res]
                    # child word colours
                    cols_w = [olds[x] if x in olds else colmap[x] for x in w]
                    aw, ar = a_of(cols_w), a_of(cols_res)
                    line5 = False
                    if choice == 3 and w and "al" in w:
                        pos = {s: w.index(s) for s in ("al", "be", "ga") if s in w}
                        first_local = min(pos, key=pos.get)
                        if (
                            first_local == "al"
                            and "be" in pos
                            and "ga" in pos
                            and pos["be"] < pos["ga"]
                        ):
                            line5 = True
                    bound = max(aw, 1) + 1 if line5 else aw
                    if choice != 3 or not line5:
                        check(
                            ar <= aw,
                            f"T5 choice={choice} w={w} sides={combo[:4]} a(w)={aw} a(res)={ar} res={res}",
                        )
                    else:
                        check(
                            ar <= max(aw, 1) + 1,
                            f"T5 line5 w={w} a(w)={aw} a(res)={ar}",
                        )
                        if ar > aw:
                            extra += 1
                    check(all(x in olds for x in res), "T5 local slot leaked")
                    cnt += 1
    print("T5 V substitutions", cnt, "line-5 increases", extra)


# ---------- T6: crossed choice (E on a, B on b') excluded by prefix comparability ----
def T6():
    nold = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    letters = ["o1", "o2"][:nold]
    slots = ["al", "be", "ga"]
    alph = letters + slots
    words = list(reduced_words(alph, 3 if nold == 1 else 3))
    terms = ["b"] + [("guard", v) for v in reduced_words(alph, 2)]

    def prefix_comparable(u, v):
        k = min(len(u), len(v))
        return u[:k] == v[:k]

    sides = [
        (f1, tau, I, f3) for f1 in (I, D) for tau in (I, D) for f3 in (I, D)
    ]  # f2=tau, f4=I
    found_comp = 0
    found_incomp = 0
    cnt = 0
    for va in itertools.product([I, D], repeat=nold):
        enva = dict(zip(letters, va))
        pa_by_f = []
        for fa in sides:
            pa = set()
            for u in words:
                for t in terms:
                    ca = as_c((u, t), enva, slots, g_before)
                    VX, _, _, B, E = V_parts(ca, *fa)
                    if VX == "w" and B != "w" and E == "w":
                        pa.add(u)
            pa_by_f.append(pa)
        for vb in itertools.product([I, D], repeat=nold):
            envb = dict(zip(letters, vb))
            for fb in sides:
                pb = set()
                for u in words:
                    for t in terms:
                        cb = as_c((u, t), envb, slots, g_before)
                        _, VY, _, B2, E2 = V_parts(cb, *fb)
                        if VY == "w" and E2 != "w" and B2 == "w":
                            pb.add(u)
                for pa in pa_by_f:
                    cnt += 1
                    for u in pa:
                        for v in pb:
                            if prefix_comparable(u, v):
                                found_comp += 1
                                if found_comp < 5:
                                    print("T6 COUNTEREX", u, v)
                            else:
                                found_incomp += 1
    check(found_comp == 0, "T6 crossed choice with prefix-comparable words")
    print("T6 trial configs", cnt, "crossed pairs (all incomparable)", found_incomp)


# ---------- T7: section 10 reversed A choice excluded (tied version) ---------------
def T7():
    cntc = 0
    cnti = 0
    for n in (3, 4):
        slots = ["v%d" % i for i in range(1, n + 1)]
        letters = ["o1"]
        alph = letters + slots
        words = list(reduced_words(alph, min(4, n + 1)))
        terms = ["b"] + [("guard", v) for v in reduced_words(alph, 2)]
        A1, A2, A3, H, isX = make_A(n, True, True, g_before)

        def cuv(c, u, v):
            return c(*[u if isX(i) else v for i in range(1, n + 1)])

        for v1 in (I, D):
            for v2 in (I, D):
                p1 = set()
                p2 = set()
                for u in words:
                    for t in terms:
                        c1 = as_c((u, t), {"o1": v1}, slots, g_before)
                        if A1(c1) == "w" and cuv(c1, I, D) != "w":
                            p1.add(u)
                        c2 = as_c((u, t), {"o1": v2}, slots, g_before)
                        if A2(c2) == "w" and cuv(c2, D, I) != "w":
                            p2.add(u)
                for u in p1:
                    for v in p2:
                        k = min(len(u), len(v))
                        if u[:k] == v[:k]:
                            cntc += 1
                            if cntc < 5:
                                print("T7 COUNTEREX", n, u, v)
                        else:
                            cnti += 1
    check(cntc == 0, "T7 reversed choice prefix-comparable")
    print("T7 reversed pairs (all incomparable)", cnti)


# ---------- T8: upper witnesses M_r on rows 1,2 (before) and 3 (dark word) ----------
def M(r, hs, row, g):
    Cop = C_ops(row, g)
    if r == 3:
        return Cop(*hs)
    U = V_row(row, bar=(r - 1) % 2 == 0)  # U_{r-1}: V for r-1 odd, Vbar for r-1 even
    lead = hs[: r - 4]

    def c(al, be, ga):
        return M(r - 1, list(lead) + [al, be, ga], row, g)

    return U(c, *hs[r - 4 :])


def T8():
    for r in range(3, 9):
        names = ["h%d" % i for i in range(1, r + 1)]
        # row 3 dark word
        hs = [symletter(x) for x in names]
        res, term = flatten(M(r, hs, 3, g_erased))
        check(reduce_first(res) == names and term == "b", f"T8 row3 r={r} {res}")
        # rows 1,2: guard hits iff odd (row1) / even (row2) arguments identities
        for row in (1, 2) if r <= 8 else ():
            for bits in itertools.product([0, 1], repeat=r):
                hs = [I if b else D for b in bits]
                v = M(r, hs, row, g_before)
                need = [i for i in range(r) if (i % 2 == 0) == (row == 1)]
                expect = all(bits[i] for i in need)
                check((v == "w") == expect, f"T8 row{row} r={r} bits={bits} v={v}")
    print("T8 witnesses M_3..M_8 PASS" if not fails else "T8 done")


def T9_guard_variant():
    # first parity, A3 with H replaced by omega: two-call solution A(lambda v. C(v1,v2,I))
    for n in (3, 4, 5, 6):

        def mkA3w(c):
            Xv = lambda i: i % 2 == 1
            inner = c(*[I if Xv(i) else K("w") for i in range(1, n + 1)])
            return c(*[K(inner) if Xv(i) else I for i in range(1, n + 1)])

        A1, A2, A3, H, isX = make_A(n, False, False, g_before)
        for row, Aop in ((1, A1), (2, A2), (3, mkA3w)):
            Cop = C_ops(row, g_before)
            c = lambda *v: Cop(v[0], v[1], I)
            check(Aop(c) == "w", f"T9 variant row{row} n={n}")
        # with the real guard, row 3 fails for this candidate
        Cop = C_ops(3, g_before)
        c = lambda *v: Cop(v[0], v[1], I)
        check(A3(c) != "w", f"T9 real guard rejects n={n}")
    print("T9 guard-variant two-call solution checked")


if __name__ == "__main__":
    sel = sys.argv[1:2] or [
        "T1",
        "T2",
        "T3T4",
        "T5",
        "T6",
        "T7",
        "T8",
        "T9_guard_variant",
    ]
    for name in sel:
        globals()[name]()
    print("FAILURES", len(fails))
    sys.exit(1 if fails else 0)
