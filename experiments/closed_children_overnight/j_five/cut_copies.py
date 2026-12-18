"""Direct scans and clips for cut_copies.md. Standard library, Python 3.9+."""
from collections import Counter, defaultdict
from random import Random


def shuffled(rng, xs):
    a = list(xs)
    rng.shuffle(a)
    return a


def first(xs):
    return list(dict.fromkeys(xs))


def fire(word, who, slots, emit, stop, pays, stats):
    # Pairs are physical positions. An equal pair in different
    # places means the same filling, with the earliest one winning.
    for mark, payer in pays:
        if (who, mark) in word:
            assert word.index((who, payer)) < word.index((who, mark))
            stats["payments"] += 1
    inputs = [s for i, s in word if i == who and s in slots]
    stats["duplicates"] += len(inputs) - len(set(inputs))
    seen, out = set(), []
    for i, s in word:
        if i != who or s not in slots:
            out.append((i, s))
        elif s not in seen:
            seen.add(s)
            out.extend(emit.get(s, ()))
            if s == stop:
                stats["stops"] += 1
                break
    return out, first(inputs)


def subcase(rng, stats):
    # One of each of the three kinds of end and two full B readers.
    # r is an exterior reader. j is in the exterior region everywhere.
    words = "ELTFFFr"
    choices = "jekt"
    b = rng.randint(1, 4)
    children = list(range(-b, 0))
    leading = -1
    routes, body, pay_at = [], [], []
    needs = defaultdict(set)
    for t, w in enumerate(words):
        last = {"E": "e", "L": "k", "T": "t"}.get(w, "t")
        legal = choices[:choices.index(last) + 1]
        g = "k" if w == "L" else rng.choice(legal)
        v = "k" if w == "L" else rng.choice(legal)
        h = "k" if w == "L" else rng.choice(legal)
        at = dict(g=g, w=g, v=v, h=h)
        site = {s: [] for s in choices}
        site[g].extend("gmw")
        site[h].insert(0, "h")
        if w == "L" or rng.randrange(2):
            site[v].append("v")
        else:
            site[v].insert(0, "v")
        body.append(site)
        # Routes in P just after K. P has no B at E, no Z
        # on T or L. R keeps the old exterior reading.
        locations = {}
        for name, p in {**at, "u": "u", "z": "z"}.items():
            if w == "r" or p == "j":
                region = "out"
            elif w == "E" or (w in "LT" and p in "zt"):
                continue
            elif p == "k":
                region = name
            else:
                region = "U" if p in "eu" else "Z"
            locations[name] = region
            needs[name].add(region)
        routes.append(locations)
        pay_at.append("v" if w == "L" else rng.choice("gvh"))

    order = {z: shuffled(rng, children) for z in ("out", "U", "Z", *"gwvh")}
    order["v"].remove(leading)
    order["v"].insert(0, leading)
    blocks = {}
    c = 1
    for z in ("out", "U", "Z"):
        blocks[z] = list(range(c, c+b+1))
        c += b+1
    # Each block starts with an unused guard. Copy 0 leads only at K.
    all_p = list(range(c))
    ranks = {}
    for z, xs in blocks.items():
        ranks[z] = xs + shuffled(rng, [j for j in all_p if j and j not in xs]) + [0]
    ranks["K"] = [0] + shuffled(rng, all_p[1:])
    used = defaultdict(list)
    for d, regions in needs.items():
        for z in sorted(regions):
            for j, child in enumerate(order[z]):
                source = blocks[z][j+1] if z in blocks else 0
                used[source, d].append(child)
        stats["mixed"] += int(len(regions) > 1)

    H = c
    outside_first = bool(rng.randrange(2))

    def run(expand):
        rows = []
        for t, typ in enumerate(words):
            def pieces(i, s):
                output = []
                if expand:
                    output.extend((q, s) for q in used[i, s])
                output.append((i, s))
                # Right reservations and passive unused positions.
                if s not in "mn":
                    output.append((i, "/" + s))
                return output

            def strand(items):
                return [v for i, s in items for v in pieces(i, s)]

            def in_part(z, letters):
                return [(i, s) for i in ranks[z] for s in letters] if expand else []

            seat = [(H, "e"), (H, "u")] + in_part("U", "eu")
            seat += in_part("K", "k") + [(H, "k"), (H, "z"), (H, "t")]
            seat += in_part("Z", "zt")
            copies = [H] + (ranks["out"] if expand else [])
            raw = [(i, s) for i in copies for s in "eukzt"]
            if typ == "r":
                seq = [(i, s) for i in copies
                       for s in ("jeukzt" if outside_first else "eukztj")]
                if expand:
                    seq += seat  # exterior extras are late
            else:
                seq = [(i, "j") for i in copies] + seat
                if expand:
                    seq += raw   # original B blocks after the interleaving
            word = strand(seq)
            traces = {}
            for i in copies + (order["v"] if expand else []):
                a, b1 = [], []
                if i >= 0:
                    emissions = {s: strand((i, x) for x in body[t][s]) for s in choices}
                    word, a = fire(word, i, choices, emissions,
                                   {"E": "e", "L": "k", "T": "t"}.get(typ), (), stats)
                # A later call pays m at g, except in a restarted
                # suffix, where m was already paid by a stock copy.
                new = {pay_at[t]: strand((i, d) for d in "anq")}
                word, b1 = fire(word, i, "uzgvh", new, "v" if typ == "L" else None,
                                [("m", "g")] if i >= 0 else [], stats)
                word, b2 = fire(word, i, "a", {}, None, [("n", "a")], stats)
                traces[i] = a, b1, b2
            rows.append((word, traces))
        return rows

    base, lifted = run(False), run(True)
    for t, (a, d) in enumerate(zip(base, lifted)):
        original, expected = a
        current, traces = d
        for i, lists in traces.items():
            for seen, ref in zip(lists, expected[H]):
                assert seen == ref[:len(seen)], (words[t], i, lists, expected[H])
                stats["lists"] += 1
            if i >= 0:
                assert "j" in lists[0]
            if words[t] in "Fr":
                assert lists[1:] == expected[H][1:]
                if i >= 0:
                    assert lists[0] == expected[H][0]
        def demanded(row):
            return first(name for _, name in row)
        assert demanded(original) == demanded(current), (words[t], original, current)
        # If n is in a K child, some newly executed suffix has n
        # before every surviving stock occurrence there.
        r = routes[t].get(pay_at[t])
        if r in ("g", "h", "v") and (H, "n") in original:
            i = order[r][0]
            j = current.index((i, "n"))
            assert all(j < p for p, (owner, s) in enumerate(current)
                       if owner >= 0 and s == "n")
            stats["priority"] += 1
        stats["orders"] += 1
    stats["single keys"] += 1


def return_case(rng, stats):
    # Each call except the last two makes a child containing a
    # further triple of positions. At depth h the child is v.
    b, depth = rng.randint(1, 4), rng.randint(1, 5)
    centre, top = b+1, 2*b+2
    outside = list(range(top+1, top+3+b))
    all_copies = list(range(top+1)) + outside
    extra = list(range(-b, 0))
    left = list(range(1, centre))
    right = list(range(top-1, centre, -1))
    take = {"A": left, "C": right, "O": outside[1:], "M": [centre]*b}
    blocks = {z: shuffled(rng, extra) for z in take}
    words = "LLFFFO"
    # Gap d at each level crosses from A to C on different tracks.
    side = {t: ["l" if ch == "L" or t == 2 else
                "r" if t == 3 else rng.choice("lr") for _ in range(depth)]
            for t, ch in enumerate(words)}
    stats["both sides"] += depth*b
    reserved = defaultdict(list)
    for z in take:
        for owner, child in zip(take[z], blocks[z]):
            if z in "OAC":
                for p in range(depth):
                    reserved[owner, f"d{p}"].append(child)
            if z in "OA":
                for p in range(depth):
                    reserved[owner, f"g{p}"].append(child)
            if z in "OM":
                reserved[owner, "x"].append(child)

    def run(expand):
        result = []
        sequence = all_copies if expand else [0]

        def triple(i, p):
            return [(i, f"{s}{p}") for s in "lkr"]

        for t, ch in enumerate(words):
            def seats(i, s):
                owners = reserved[i, s] if expand else []
                return [(q, s) for q in [*owners, i]]

            def v(i):
                positions = seats(i, "x") + [(i, "/x")]
                if expand and i < top:
                    extra_triple = triple(i+1, 0)
                    positions = (extra_triple + positions if i < centre
                                 else positions + extra_triple)
                return positions

            layout = sequence
            if expand and ch == "O":
                layout = outside + list(range(top, -1, -1))
            row = [tok for i in layout for tok in triple(i, 0)]
            traces = {}
            for i in sequence + (blocks["M"] if expand else []):
                trace = []
                if i >= 0:
                    for p in range(depth):
                        l, k, r = (f"{s}{p}" for s in "lkr")
                        d = f"d{p}"
                        out = {key: [] for key in (l, k, r)}
                        out[side[t][p]+str(p)] += seats(i, d)
                        out[l] += seats(i, f"g{p}") + [(i, f"m{p}")]
                        # On the exterior reader the nested gap
                        # can come from a different placement.
                        out[l if ch == "O" else k] += (
                            v(i) if p+1 == depth else triple(i, p+1))
                        row, a = fire(row, i, (l, k, r), out,
                                      k if ch == "L" else None, (), stats)
                        trace.append(a)
                # Each supplying copy also pays its marks m.
                slots = [f"d{p}" for p in range(depth)] + ["x"]
                owed = [(f"m{p}", f"g{p}") for p in range(depth)] if i >= 0 else []
                slots.extend(f"g{p}" for p in range(depth))
                row, a = fire(row, i, slots, {"x": [(i, "a"), (i, "n")]},
                              "x" if ch == "L" else None, owed, stats)
                trace.append(a)
                row, a = fire(row, i, ["a"], {}, None, [("n", "a")], stats)
                trace.append(a)
                traces[i] = trace
            result.append((row, traces))
        return result

    raw, full = run(False), run(True)
    for ch, (ref, traces0), (seq, traces) in zip(words, raw, full):
        assert first(s for _, s in ref) == first(s for _, s in seq)
        for i, trace in traces.items():
            expected = traces0[0] if i >= 0 else traces0[0][-2:]
            for x, y in zip(trace, expected):
                assert x == y[:len(x)], (ch, i, x, y)
                assert ch == "L" or x == y
                stats["lists"] += 1
        if ch != "O":
            n = seq.index((blocks["M"][0], "n"))
            assert all(n < j for j, (i, s) in enumerate(seq) if s == "n" and i >= 0)
            if ch == "L":
                assert [i for i, s in seq if s == "n"] == [blocks["M"][0]]
            stats["priority"] += 1
        stats["orders"] += 1
    stats["returns"] += 1


if __name__ == "__main__":
    for seed, trial in ((210066, subcase), (210067, return_case)):
        totals = Counter()
        rng = Random(seed)
        for _ in range(500):
            trial(rng, totals)
        print(seed, dict(sorted(totals.items())))
