"""A return, a distinguished activation, then three competing suffixes.

Python 3.9+, standard library. A local finite word model for the J draft.
A primitive step sees actual positions, never a region or a desired winner.
The reference uses the output of just one original run. No lambda-term
realization of these tables, or general lifting theorem, is assumed.
"""
from collections import Counter, defaultdict
from random import Random

CENTRE = "tijlrpq"
END = "tij"
OUT = "ef"
TRACKS = CENTRE + OUT
# The first two orders reverse the two sides of v.
START = dict(t="gAav", i="gAav", j="gAav", l="gAavhCc", p="gAavhCc",
             r="hCcvgAa", q="hCcvgAa", e="vghaAcC", f="ghcCaAv")
D_AT = dict(t="v", i="v", j="v", l="g", r="g", p="v", q="v", e="h", f="v")
Y_AT = dict(t="w", i="d", j="z", l="d", r="d", p="d", q="w", e="d", f="z")
SITES = ("gAavhCc", "dNfwQzs", "uYbWkDnZ")
DEBTS = "ACNQYWDZ"
ACTIVE = "acfsuknb"
MIDDLE = "wdz"
INDEX = ("x", "ghv", MIDDLE)


def table(t, stage, idx):
    if stage == 0:
        return START[t], t in END
    if stage == 1:
        d = "dN" if D_AT[t] == idx else ""
        v = "z"+d+"Qw" if t in "qf" else "wQ"+d+"z"
        return {"g": d+"f", "h": d+"s", "v": v}[idx], t in END and idx == "v"
    block = ("uY" if Y_AT[t] == idx else "") + {"w": "bW", "d": "kD", "z": "nZ"}[idx]
    return block, (t, idx) in (("i", "d"), ("j", "z"))


class Run:
    """A birth is (actual run, stage). Stage site alphabets are disjoint.

    A position is (run, site, subdivision), except that a terminal
    token records its stage instead of a subdivision.
    """

    sites, index, ends = SITES, INDEX, END
    response = staticmethod(table)

    def __init__(self, order):
        self.words = {t: [(j, "x", None) for j in seq] for t, seq in order.items()}
        self.free = {p for w in self.words.values() for p in w}
        self.born = set()
        self.lost = Counter()
        self.probes = {}

    def split(self, key, labels):
        assert key in self.free
        parts = [(*key[:2], j) for j in labels]
        assert len(parts) == len(set(parts))
        self.free.remove(key)
        assert self.free.isdisjoint(parts)
        self.free.update(parts)
        for word in self.words.values():
            if key in word:
                k = word.index(key)
                word[k:k+1] = parts
        return parts

    def clip(self, t, key):
        assert t in self.ends
        word = self.words[t]
        k = word.index(key)
        self.lost[t] += sum(p[1] == "T" for p in word[k+1:])
        del word[k+1:]

    def step(self, birth, stage, ports):
        assert (birth, stage) not in self.born
        self.born.add((birth, stage))
        assert set(ports) == set(self.index[stage])
        use = {}
        for idx, packet in ports.items():
            assert packet
            for p in packet:
                assert p in self.free and p not in use
                use[p] = idx
        self.free.difference_update(use)
        self.free.update((birth, s, None) for s in self.sites[stage] if s.islower())
        for t, word in self.words.items():
            seen, out, emitted = "", [], set()
            for k, p in enumerate(word):
                if p not in use:
                    out.append(p)
                    continue
                a = use[p]
                if a in seen:
                    continue
                seen += a
                block, stop = self.response(t, stage, a)
                for z in block:
                    if z not in emitted:
                        out.append((birth, z, None))
                        emitted.add(z)
                if stop:
                    self.lost[t] += sum(x[1] == "T" for x in word[k+1:])
                    out.append((birth, "T", stage))
                    break
            self.words[t] = out
            self.probes[birth, stage, t] = seen
        return self


def sub(run, j, names, label):
    for x in names:
        run.split((j, x, None), [label, None])


def complete(run, j, spare=()):
    run.step(j, 0, {"x": [(j, "x", None), *spare]})
    sub(run, j, "gh", "side")
    run.split((j, "v", None), ["<", "centre", None, ">"])
    run.step(j, 1, {a: [(j, a, None)] for a in "ghv"})
    run.step(j, 2, {a: [(j, a, None)] for a in MIDDLE})


def one():
    run = Run(dict.fromkeys(TRACKS, [0]))
    complete(run, 0)
    output = {t: "".join(p[1] for p in w if p[2] is None or p[1] == "T")
              for t, w in run.words.items()}
    assert output["t"].endswith("ZT") and output["i"].endswith("DT")
    assert output["j"].endswith("ZT")
    return output, {(s, t): w for (_, s, t), w in run.probes.items()}


def perm(rng, group):
    return rng.sample(list(group), len(group))


def install(m, rng, defect=""):
    # Every letter of b_jobs names an input block for the first restart.
    # Each letter of g_jobs names a *different* last-stage birth.
    ws = ["W"+str(i) for i in range(m)]
    g_jobs = ["D", "Z"] + ws
    b_jobs = ["main"] + g_jobs
    n = len(b_jobs)
    c, e = m+n, 2*(m+n)
    sides = {"A": list(range(m)), "C": list(range(e, e-m, -1))}
    outer = {t: [t+str(h) for h in range(m)] for t in OUT}
    if defect == "share":
        assert m == 1
        outer["f"] = outer["e"]
    ext = {j: "outside"+j for j in b_jobs}
    turns = list(range(e+1))
    full = turns + list(dict.fromkeys(outer["e"]+outer["f"])) + list(ext.values())
    orders = {t: full if t not in END else [0] for t in CENTRE}
    order = {b: perm(rng, range(m)) for b in ("A", "C", "e", "f", "w")}
    for t in OUT:
        groups = outer[t] + [z for z in outer[OUT.replace(t, "")] if z not in outer[t]]
        orders[t] = (groups + [ext[j] for j in perm(rng, g_jobs)+["main"]]
                     + list(reversed(turns)))
        if defect == "outer" and t == "e":
            # Move the return's exterior suppliers to the front of the
            # entire piece rather than its own later group.
            ordered = orders[t]
            k = len(groups)
            orders[t] = ordered[k:k+n] + groups + ordered[k+n:]
        assert set(orders[t]) == set(full)
    run = Run(orders)
    for j in full:
        if isinstance(j, int) and 0 < j <= e:
            complete(run, j, [(j-1, "v", "<" if j <= c else ">")])
        else:
            complete(run, j)
    # Keep a complete guard on each side. All spares for the restart
    # follow *all* requested output blocks on that side.
    left = dict(zip(perm(rng, g_jobs)+["main"], range(m, c)))
    right = dict(zip(perm(rng, g_jobs)+["main"], range(e-m, c, -1)))
    if defect == "steal":
        right["D"] = e
    run.split((c, "v", "centre"), b_jobs)
    for t in END:
        run.clip(t, (c, "v", "main"))
    for j in b_jobs:
        ports = {x: [(z, x, "side") for z in (left[j], right[j], ext[j])] for x in "gh"}
        ports["v"] = [(c, "v", j), (ext[j], "v", "centre")]
        run.step(j, 1, ports)
        for x in MIDDLE:
            if j == "main":
                leads = {"w": ws, "d": ["D"], "z": ["Z"]}[x]
                rest = perm(rng, [h for h in g_jobs if h not in leads])
                slots = leads+rest
            else:
                slots = ["front"]
            run.split((j, x, None), slots+[None])
        if j == "main":
            run.clip("i", ("main", "d", None))
        run.step(j, 2, {x: [(j, x, None)] for x in MIDDLE})
    # Switch the terminal reading from the old suffix to its new supply.
    run.clip("i", ("main", "d", "D"))
    run.clip("j", ("main", "z", "Z"))
    for h in perm(rng, g_jobs):
        run.step("new"+h, 2, {x: [("main", x, h), (h, x, "front")] for x in MIDDLE})
    give = {}
    for b, sources in {**sides, **outer, "w": ["new"+h for h in ws]}.items():
        for j, r in zip(sources, order[b]):
            for x in ACTIVE:
                if (j, x, None) in run.free:
                    give[j, x, None] = (x, r)
    for x in "dz":
        for a in "ubkn":
            seq = perm(rng, range(m))
            order[x, a] = seq
            for p in run.split(("new"+x.upper(), a, None), seq):
                give[p] = (a, p[-1])
    assert set(give) <= run.free
    return run, give, order, (c, e)


def leaf(t, a):
    if t in OUT:
        return t
    if a in "aAf":
        return "C" if t in "rq" else "A"
    if a in "cCs":
        return "A" if t in "rq" else "C"
    if a == "Q":
        return "Q"
    if a in "uY":
        a = {"w": "W", "d": "D", "z": "Z"}[Y_AT[t]]
    if a in "kDN":
        return leaf(t, {"g": "f", "h": "s"}[D_AT[t]]) if D_AT[t] != "v" else (
            "N" if a == "N" else "d")
    if a in "bW":
        return "w"
    assert a in "nZT"
    return "T" if a == "T" else "z"


def reference(t, solo, order):
    # Repeat the single-run output, without reading the physical schedule.
    from itertools import groupby
    first = {}
    for b, seq in groupby(solo, key=lambda x: leaf(t, x)):
        block = list(seq)
        if b in order:
            for j in order[b]:
                for a in block:
                    first.setdefault((a, j) if a in ACTIVE else a, None)
        else:
            for a in block:
                if a in ACTIVE:
                    for j in order[b, a]:
                        first.setdefault((a, j), None)
                else:
                    first.setdefault(a, None)
    return list(first)


def check(m, rng, defect=""):
    original, expected = one()
    run, give, order, (c, e) = install(m, rng, defect)
    stats, early = Counter(), defaultdict(set)
    for (_, s, t), probe in run.probes.items():
        assert (expected[s, t].startswith(probe) if t in END else expected[s, t] == probe)
        stats["probes"] += 1
    for t, word in run.words.items():
        first = {}
        for p, x in enumerate(word):
            if x in give:
                first.setdefault(give[x], p)
            elif x[1] in DEBTS+"T":
                first.setdefault(x[1], p)
        want = reference(t, original[t], order)
        if list(first) != want:
            if defect:
                return "order"
            raise AssertionError((t, list(first), want))
        if t in END:
            assert word[-1] == ({"t": "main", "i": "newD", "j": "newZ"}[t], "T",
                                1 if t == "t" else 2)
            assert sum(x[1] == "T" for x in word) == 1
            assert run.lost[t]
            stats["tokens"] += 1
        # Last primary includes the final requested gap copy, not only marks.
        last = {}
        for x, k in first.items():
            last[leaf(t, x[0])] = k
        for p, x in enumerate(word):
            j, a, _ = x
            if a not in DEBTS:
                continue
            b = leaf(t, a)
            if p <= last[b]:
                early[x].add(b)
            else:
                stats["late"] += 1
            if defect:
                continue
            if b == "A":
                winner = j in range(m)
            elif b == "C":
                winner = isinstance(j, int) and e-m < j <= e
            elif b in OUT:
                winner = str(j).startswith(b)
            elif b in ("d", "z"):
                winner = j == "new"+b.upper()
            elif b == "w":
                winner = str(j).startswith("newW")
            else:
                winner = j == "main"
            if not winner:
                assert p > last[b], (t, x, b, p, last[b])
                stats["competitors"] += 1
        stats["orders"] += 1
    if any(len(bs) > 1 for bs in early.values()):
        if defect:
            return "separation"
        raise AssertionError(early)
    return stats


def inherited_exterior():
    # Only W matters for separation. A fresh suffix birth in the middle
    # of t also produces the earliest W in the restarted group on e.
    # It must still lose to the *whole* independent e group there.
    def sample(defect):
        run, _, _, _ = install(1, Random(521), defect)
        w = ("newW0", "W", None)
        first = lambda t: next(p for p in run.words[t] if p[1] == "W")
        assert first("t") == w
        e = run.words["e"]
        local = next(p for p in e if p[1] == "W" and p[0] not in ("e0", "f0"))
        assert local == w
        last = max(i for i, p in enumerate(e) if p[0] == "e0")
        return first("e") == w, e.index(w) > last

    assert sample("") == (False, True)
    assert sample("outer") == (True, False)


def test():
    assert len(set("".join(SITES))) == sum(map(len, SITES))
    stats = Counter()
    rng = Random(521)
    for m in (1, 2, 3, 5):
        for _ in range(8):
            stats.update(check(m, rng))
    assert check(1, rng, "share") == "separation"
    assert check(3, rng, "steal") == "order"
    inherited_exterior()
    print("32 joint orders,", dict(sorted(stats.items())), "three incorrect schedules rejected")


if __name__ == "__main__":
    test()
