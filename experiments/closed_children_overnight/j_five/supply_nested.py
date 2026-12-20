"""Two nested turns at different reader sets. Small word tables. Python 3.9+.

The complete outer history inserts a turn at v. The new suffix there opens
m at one key, then makes a second turn at z. One reader ends within both
turns, two see m in an outer side and two are old exterior readers.
The source comparison below expands a literal word, without any copies.
"""
from collections import Counter, defaultdict
from random import Random
from supply_restart import Run

ALL = "ipqlref"
OUT = "ef"
CENTRE = "ipq"


class TwoTurns(Run):
    sites = ("gAvCh", "PNQm", "aLzRb", "DYWZ")
    index = ("x", "gvh", "m", "azb")
    ends = "i"

    def __init__(self, order, rules):
        self.rules = rules
        super().__init__(order)

    def response(self, t, stage, key):
        outer, inner, where, last = self.rules[t]
        if stage == 0:
            return outer, t == "i"
        if stage == 1:
            word = dict(g="P", h="Q", v="N")[key]
            return word + ("m" if key == where else ""), t == "i" and key == "v"
        if stage == 2:
            return inner, t == "i"
        return ("Y" if key == last else "") + dict(a="D", z="W", b="Z")[key], (
            t == "i" and key == "z")


def source(t, rules):
    """Independently expand the single source, keeping its leaf labels."""
    outer, inner, where, last = rules[t]
    leaves, probes = {}, {}

    def side(w, k, pivot):
        return "left" if w.index(k) < w.index(pivot) else "right"

    def expand(w, region):
        for x in w:
            if x in "ghv":
                b = "N" if x == "v" else side(outer, x, "v")
                leaves[dict(g="P", h="Q", v="N")[x]] = b
                if x == where:
                    expand(inner, "" if x == "v" else b)
            elif x in "azb":
                b = region or ("new" if x == "z" else "inner"+side(inner, x, "z"))
                if x == last:
                    leaves["Y"] = b
                leaves[dict(a="D", z="W", b="Z")[x]] = b
            elif x in "AC":
                leaves[x] = side(outer, x, "v")
            else:
                assert x in "LR"
                leaves[x] = region or "inner"+side(inner, x, "z")

    expand(outer, "")
    if t in OUT:
        leaves = dict.fromkeys(leaves, t)
    for i, w in enumerate(("x", outer, "m", inner)):
        probes[i] = "".join(x for x in w if x.islower())
    return leaves, probes


def end_stages(r, j, parts):
    r.step(j, 2, {"m": parts})
    for a in "ab":
        r.split((j, a, None), ["side", None])
    r.split((j, "z", None), ["<", "front", None, ">"])
    r.step(j, 3, {a: [(j, a, None)] for a in "azb"})


def begin_suffix(r, j, parts):
    r.step(j, 1, parts)
    r.split((j, "m", None), ["front", None])
    end_stages(r, j, [(j, "m", None)])


def execute(rules, defect=""):
    # Inner output guards 0,4, turn 2. Its exterior order is epsilon
    # then 4 down to 0. Each number gets its own supplier at m.
    inner = ["i"+str(k) for k in range(5)]
    ext = ["extra", *reversed(inner)]
    jobs = ext + ["N"]
    c, e = len(jobs)+1, 2*(len(jobs)+1)
    outer = list(range(e+1))
    eps = {d: "out"+d for d in jobs}
    main = outer + list(eps.values())
    orders = {t: [0] if t == "i" else main+list(OUT) for t in ALL}
    for t in OUT:
        rest = [t, OUT.replace(t, "")]
        if defect == "exterior" and t == "e":
            orders[t] = list(eps.values()) + rest + outer[::-1]
        else:
            orders[t] = rest + list(eps.values()) + outer[::-1]
    r = TwoTurns(orders, rules)
    for j in main+list(OUT):
        p = [(j, "x", None)]
        if j in outer[1:]:
            p.append((j-1, "v", "<" if j <= c else ">"))
        r.step(j, 0, {"x": p})
        for a in "gh":
            r.split((j, a, None), ["side", None])
        r.split((j, "v", None), ["<", "front", None, ">"])
        begin_suffix(r, j, {a: [(j, a, None)] for a in "gvh"})

    r.split((c, "v", "front"), ["N"]+ext)
    r.clip("i", (c, "v", "N"))
    for k, d in enumerate(jobs, 1):
        ports = {a: [(j, a, "side") for j in (k, e-k, eps[d])] for a in "gh"}
        ports["v"] = [(c, "v", d), (eps[d], "v", "front")]
        begin_suffix(r, "s"+d, ports)

    # m occurs inside v on i,p,q only. On l,r it first occurs in
    # the appropriate side blocks. The same packet must serve both.
    r.split(("sN", "m", "front"), inner+["extra"])
    r.clip("i", ("sN", "m", "i0"))
    for k, j in enumerate(inner+["extra"]):
        p = [("sN", "m", j), ("s"+j, "m", "front")]
        if 0 < k < 5:
            p.append((inner[k-1], "z", "<" if k <= 2 else ">"))
        end_stages(r, j, p)

    ports = {a: [(j, a, "side") for j in ("i1", "i3", "extra")] for a in "ab"}
    mid = "i3" if defect == "token" else "i2"
    ports["z"] = [(j, "z", "front") for j in (mid, "extra")]
    r.step("new", 3, ports)
    return r, dict(left=0, right=e, innerleft="i0", innerright="i4",
                   N="sN", new="new", e="e", f="f")


def choices(rng):
    rules = {"i": ("gAv", "aLz", "v", "z")}
    for t in ALL[1:]:
        outer = rng.choice(("gAvCh", "hCvgA"))
        inner = rng.choice(("aLzRb", "bRzaL"))
        where = "v" if t in CENTRE else rng.choice("gh" if t in "lr" else "gvh")
        rules[t] = (outer, inner, where, rng.choice("azb"))
    return rules


def check(rules, stats):
    r, producer = execute(rules)
    early = defaultdict(set)
    for t in ALL:
        leaves, probes = source(t, rules)
        for (_, stage, reader), seq in r.probes.items():
            if t != reader:
                continue
            assert probes[stage].startswith(seq) if t == "i" else probes[stage] == seq
            stats["index lists"] += 1
        positions = [(i, b, a) for i, (b, a, _) in enumerate(r.words[t])
                     if a.isupper() and a != "T"]
        first = {}
        for i, b, a in positions:
            first.setdefault(a, (i, b))
        assert list(first) == list(leaves)
        assert all(first[a][1] == producer[leaf] for a, leaf in leaves.items())
        last = {leaves[a]: first[a][0] for a in leaves}
        for i, b, a in positions:
            if i <= last[leaves[a]]:
                early[b, a].add(leaves[a])
            if b != producer[leaves[a]]:
                assert i > last[leaves[a]]
                stats["competing readings"] += 1
        stats["lists"] += 1
    assert all(len(v) == 1 for v in early.values())
    assert r.words["i"][-1] == ("new", "T", 3)
    assert r.probes["new", 3, "i"] == "az"
    assert sum(x[1] == "T" for x in r.words["i"]) == 1
    stats["replaced tokens"] += r.lost["i"]


def negative(rules):
    r, _ = execute(rules, "exterior")
    assert all(next(b for b, a, _ in r.words[t] if a == "W") == "new" for t in "ie")
    r, _ = execute(rules, "token")
    assert r.words["i"][-1] == ("i2", "T", 3)
    assert r.probes["new", 3, "i"] == "a"


if __name__ == "__main__":
    rng, stats = Random(210434), Counter()
    for _ in range(48):
        rules = choices(rng)
        check(rules, stats)
        negative(rules)
    print("48 double turns,", dict(sorted(stats.items())), "two faulty schedules per case")
