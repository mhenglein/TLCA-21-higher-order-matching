"""Check substitution of sites in real scans and the thinning of payments.

Two contexts from Sections 10 and 13. A side emits w or t, ultimately
filled by x or yx. Compare fresh-name probes with the uncut typed
calculation on shared, filled letters. No decision or length search.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

import first_child as fc
from choice_words import paired
from replay import S, lam, normal, o

SLOTS = tuple("012")
DIRS = ((2, 3, 2), (2, 2, 2))
GAPS = ("", "0", "1", "2", "x0", "0x1", "1y0", "120", "2y1x0", "010", "10x1y2")
WORDS = ("AMB", "BAM", "MBA", "AABM", "BMAA", "AB", "M")
LATER = {"w": "x", "t": "yx", "x": "x", "y": "y"}


def first(xs):
    return "".join(dict.fromkeys(xs))


def typed(mode, child, end, symbolic):
    """Direct beta-eta long form with no use of the word algorithm."""
    names = "wt" if symbolic else "xy"

    def body(b, p, z, x, y):
        w, t = (x, y) if symbolic else (x, lam([o], lambda v: y(x(v))))
        if mode == 0:
            supply = fc.actual(fc.LATE, b)
            side = lam(fc.TYPES, lambda f, r, u: w(f(t(u(p)), r(p, p))))
        else:
            supply = fc.actual(fc.TWICE, b)
            side = lam(fc.TYPES, lambda f, r, u: r(w(t(u(p))), f(p, w(p))))

        def main(*xs):
            v = {"b": b, "p": p, "z": z}[end]
            for a in reversed(child):
                if a in SLOTS:
                    j = int(a)
                    v = xs[j](*([v] * fc.N[j]))
                else:
                    assert not symbolic
                    v = {"x": x, "y": y}[a](v)
            return v
        return paired(supply, lam(fc.TYPES, main), side, b, DIRS[mode])

    h, args = normal(lam([o, o, o, S, S], body))[1]
    out = []
    while args:
        assert h in (3, 4)
        out.append(names[h-3])
        (h, args), = args
    return first(out), "bpz"[h]


@lru_cache(None)
def probes(mode):
    table = {"".join(p): typed(mode, "".join(p), "z", True)
             for n in range(4) for p in permutations(SLOTS, n)}
    assert table[""] == ("", "z")
    return table


def scan(mode, seq, end):
    """Keep future sites opaque while placing indices from the present binder."""
    prefix, out = "", []
    for site, a in seq:
        if a not in SLOTS:
            out.append(site)
        elif a not in prefix:
            prefix += a
            emission, answer = probes(mode)[prefix]
            out.extend(emission)
            if answer != "z":
                return out, answer, True
    return out, end, False


def records(a, b, j):
    """Unit subdivisions of A and B. M consists of guard, mark and empty guard."""
    filling = {("A", i): x for i, x in enumerate(a)}
    filling.update({("B", i): x for i, x in enumerate(b)})
    filling.update({"front": j, "mark": j, "back": ""})
    pieces = {"A": [("A", i) for i in range(len(a))],
              "B": [("B", i) for i in range(len(b))],
              "M": ["front", "mark", "back"]}
    return filling, [[site for s in word for site in pieces[s]] for word in WORDS]


def named(seq, filling):
    return "".join(filling[s] for s in seq)


def cuts(seq, filling):
    """Lift every concrete prefix, extending across the private triple if needed."""
    word = first(named(seq, filling))
    yield []
    for i, letter in enumerate(word):
        stop = next(k for k, s in enumerate(seq) if filling[s] == letter)
        if seq[stop] == "front":
            stop += 2
            assert seq[stop] == "back"
        part = seq[:stop+1]
        assert first(named(part, filling)) == word[:i+1]
        assert ("mark" in part) == ("front" in part) == ("back" in part)
        yield part


def payments(filling, visible, sets, history):
    """Choose placements simultaneously. History records the earlier left and right."""
    keep = set()
    payer = filling["mark"]
    for j in SLOTS:
        placements = {s for s, v in filling.items() if v == j and s != "mark"}
        for seq in [*visible, *sets, *history, list(filling)]:
            earliest = next((s for s in seq if s in placements), None)
            if earliest is not None:
                keep.add(earliest)
            if "mark" in seq and j == payer:
                assert earliest is not None and seq.index(earliest) < seq.index("mark")
        for seq in [*sets, *history]:
            assert (j in named(seq, filling)) == bool(set(seq) & placements & keep)
    assert len(keep) <= len(SLOTS)*(len(visible)+len(sets)+len(history)+1)
    # Do not rerun the argument on a fresh assignment of slots at each use.
    actual = {s: v for s, v in filling.items() if s in keep}
    bits = [set(actual[s] for s in seq if s in actual) for seq in history]
    costs = [set(named(seq, filling)) & set(SLOTS) for seq in history]
    assert bits == costs
    return keep, bits[0] <= bits[1]


def trials():
    # Direct normalization is cached only by its entire concrete input.
    direct = lru_cache(None)(typed)
    stats = Counter()
    for a, b, j in product(GAPS, GAPS, "01"):
        filling, seqs = records(a, b, j)
        prefixes = [list(cuts(s, filling)) for s in seqs]
        for left, right in product(prefixes[0], prefixes[1]):
            visible = [seqs[2], seqs[3][:len(a)], seqs[5]]
            sets = [seqs[4], seqs[6]]
            keep, ok = payments(filling, visible, sets, [left, right])
            stats["histories"] += 1
            stats["rejected at this block"] += int(not ok)
            changed = len(keep) < sum(v in SLOTS for v in filling.values()) - 1
            stats["thinned"] += int(changed)
            for seq in visible:
                thinned = [s for s in seq if s in keep or filling[s] not in SLOTS]
                assert first(named(thinned, filling)) == first(named(seq, filling))
                if changed and ok:
                    for mode in range(2):
                        assert direct(mode, named(thinned, filling), "p", False) == direct(
                            mode, named(seq, filling), "p", False)
                        stats["typed after thinning"] += 1

        for seq, mode in product(seqs, range(2)):
            for part in [seq, *cuts(seq, filling)]:
                end = "p" if part is seq else "b"
                # "front" carries j, so deleting "mark" changes no first index.
                sites = [(s, filling[s]) for s in dict.fromkeys(part)
                         if s != "mark" and filling[s]]
                out, endpoint, stopped = scan(mode, sites, end)
                word = first(z for s in dict.fromkeys(out)
                             for z in (LATER[s] if s in LATER else filling[s]))
                concrete = named(part, filling)
                assert (word, endpoint) == direct(mode, concrete, end, False)
                stats["scans"] += 1
                stats["stops"] += int(stopped)
                stats["emitting stops"] += int(stopped and "w" in out)
                stats["aliased"] += int("w" in out and any(filling.get(s) == "x" for s in out))
    assert min(stats.values()) > 0
    print(dict(stats))
    print(direct.cache_info().misses, "distinct filled typed inputs")


def inner_controls():
    """One nested test from Section 13 and its argument-reversed variant.

    Check the local scan identity. These are contexts for the probe lemma,
    without an assumption that they can occur as the packed operation.
    """
    from replay import G, I, K
    slots = ("0", "1")

    @lru_cache(None)
    def literal(mode, outer, inner):
        def term(b, g, x, y, w, t):
            def child(u, v):
                def apply(word, z):
                    for a in reversed(word):
                        z = {"0": u, "1": v, "x": x, "y": y}[a](z)
                    return z
                return apply(outer, g(lam([o], lambda z: apply(inner, z))))
            c = lam([S, S], child)
            if mode == 0:
                return c(I, lam([o], lambda z: c(K(w(z)), K(b))))
            return c(lam([o], lambda z: c(K(b), K(t(z)))), w)

        def read(v):
            letters = []
            while 2 <= v[0] <= 5:
                letters.append("xywt"[v[0]-2])
                v, = v[1]
            return letters, v

        a, rest = read(normal(lam([o, G, S, S, S, S], term))[1])
        if rest[0] != 1:
            return first(a), None
        u, end = read(rest[1][0])
        return first(a), frozenset(u) if end == (6, ()) else None

    stats = Counter()
    words = ("", "0", "1", "01", "10", "x0y1", "y11x0", "x1x0y10", "x0y0", "x")
    for mode, outer in product(range(2), words):
        pi = first(a for a in outer if a in slots)
        if literal(mode, pi, "")[1] is None:
            continue
        for inner in words:
            predicted = set(inner) - set(slots)
            for i in sorted(set(inner) & set(slots)):
                emission = literal(mode, pi, i)[1]
                if emission is None:
                    predicted = None
                    break
                predicted.update(emission)
            w, u = literal(mode, outer, inner)
            assert w == literal(mode, outer, "")[0]
            assert (u is None) == (predicted is None)
            if u is not None:
                assert set(w) | u == set(w) | predicted
                stats["different raw inner supports"] += int(u != predicted)
            stats["inner probes"] += 1
            stats["forbidden"] += int(u is None)
            stats["inner emission"] += int(u is not None and bool(u & set("wt")))
            if u is not None:
                assert literal(mode, outer, inner[::-1])[1] == u
    assert literal(0, "x0y1", "1") == ("xyw", frozenset("wx"))
    assert literal(0, "01", "1") == ("w", frozenset("w"))
    assert all(stats.values())
    print(dict(stats))


def scopes():
    """Compare input records with free variables of a typed binding template.

    The rigid operators expose a scan's two scopes and a repeated join.
    This checks lexical scope only, independently of probe success.
    """
    from replay import Term, arrow
    from rows import P
    roots = ("outer", "left", "right", "nested")
    sites = roots + ("A", "B")  # one own side per call and two terminal sites
    slots = {name: Term(P, "var") for name in roots}
    # Compute inputs before adding that operation's side. The right child
    # itself has a scan. Its own side is already in the outer input.
    inputs = {}
    def call(v, child):
        inputs[v] = child
        return child | {v}
    tree = call("outer", call("left", {"A"}) | call("right", call("nested", {"B"})))
    assert tree == set(sites)

    def free(t):
        if t.head == "var":
            return {t}
        a, b = t.args
        return free(b) - {a} if t.head == "lam" else free(a) | free(b)

    def syntax(p, m, i, j):
        def make(op, join, b, c):
            def site(s):
                v = slots[j](b, c) if s == m else b
                return slots[i](v, v) if s == p else v
            def step(v, child):
                return op(Term(arrow(P, o), "lam", slots[v], child), site(v))
            combine = lam([o, o], lambda l, r: join(l, join(r, l)))
            return step("outer", combine(step("left", site("A")),
                                        step("right", step("nested", site("B")))))
        return lam([arrow(arrow(P, o), o, o), P, o, o], make)

    stats = Counter()
    for p, m, i, j in product(sites, sites, roots, roots):
        written = syntax(p, m, i, j)
        in_scope = p in inputs[i] and m in inputs[j]
        assert (not free(written)) == in_scope
        stats["scope checks"] += 1
        if in_scope:
            normal(written)
            stats["common receiver" if i == j else "same number, different binders"] += 1
    assert "A" in inputs["outer"] and "B" in inputs["outer"]
    assert "B" not in inputs["left"] and all(v not in inputs[v] for v in roots)
    print(dict(stats))


def counterchecks():
    # Paying mark 1 using an earlier placement only on the first word
    # changes the second word from a miss into an apparent p-stop at x=I.
    assert typed(0, "110", "b", False) == typed(0, "10", "b", False)
    assert typed(0, "101", "b", False) == ("", "b")
    assert typed(0, "01", "b", False) == ("x", "p")
    # A historical sole left occurrence matters even after all its
    # current ordered readings have been lost.
    marks, seqs = records("", "", "0")
    assert not payments(marks, [], [], [seqs[-1], []])[1]
    assert payments(marks, [], [], [[], []])[1]
    print("negative controls: a late placement and a forgotten left bit")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    scopes()
    counterchecks()
    inner_controls()
    trials()
