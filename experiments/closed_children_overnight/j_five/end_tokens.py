"""Test stopping with an endpoint recorded by one extra protected track.

Python 3.9+, -B. These finite tests use local word rules. They do not
implement diagram saturation. Give a type for a symbolic budget at J.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import comb, prod
from random import Random
from type_tower import bounds, parse, types


def height(r):
    if r < 1:
        raise ValueError("r must be positive")
    if r > 4096:  # display limit only
        return "288 + 2048*(r + (r-2)*2^(r-1) + 2)"
    return 288 + 2048*(r + (r-2)*2**(r-1) + 2)


def budget(text, r=None):
    order, size, m, branch, x = bounds(parse(text))
    arrows = (size-1)//2
    print(f"order {order}, size {size}, m = {m}, M = {branch}")
    print(f"proposed budget t_h({x}), h = t_4({min(arrows, 2*m)+1})")
    print("t_0(x) = x, t_(i+1)(x) = 2^t_i(x)")
    if r is not None:
        print("assuming at most", r, "packed shifts, h =", height(r))


def numbers():
    count = 0
    for l in range(9):
        for a, order, _ in types(l):
            if order > 5:
                continue
            _, _, m, _, x = bounds(a)
            assert x == 65 + 2*l and 1 <= m <= l+1
            ks = []
            exponents = []
            for y in a:
                # k is the number of arrows in this parameter.
                costs = [1+sum(1+len(s) for s in c) for c in y]
                k = sum(costs)
                ks.append(k)
                z = sum(prod(len(s)+2 for s in c) for c in y)
                assert z <= 2**k
                exponents.append(2**z)
            assert sum(1+k for k in ks) == l
            assert sum(exponents) <= 2**(2**l)
            count += 1
    for r in range(1, 65):
        joins = r + sum((j-1)*comb(r, j) for j in range(1, r+1))
        assert joins <= 2**(2*r)
        units = joins + 1 + (joins+1)
        assert height(r) == 256 + units*8*128 + 32 < 2**(2*r+14)
    assert height(2) == 8480 and height(1) <= 65536
    # For v >= 16, v^2 - 2v - 14 is positive and increasing.
    assert 16**2 > 2*16+14
    print("order <= 5 types", count, "shift counts", 64)
    budget("(("+"(o -> o -> o) -> "*4+"o) -> o) -> o", 2)


# A letter is (piece, name). Names start with g for a gap, t for a
# terminal token and # for a mark of the label being checked.
def prefix(w, v):
    return w == v[:len(w)]


def until_mark(w):
    for i, (_, name) in enumerate(w):
        if name.startswith("#"):
            return w[:i]
    return w


def visible(w):
    return tuple((i, s) for i, s in w if s[0] != "#")


def has_token(w):
    return any(s[0] == "t" for _, s in w)


def physical(w, endpoint, slots, table, step):
    # Physical scan, retaining marks, with an actual endpoint (no tokens).
    used = ()
    out = []
    emitted = set()
    for i, s in w:
        if s not in slots:
            out.append((i, s))
            continue
        j = slots[s]
        if j not in used:
            used += (j,)
            block, stop = table[used]
            for site in block:
                if site not in emitted:
                    emitted.add(site)
                    out.append((i, site+step))
            if stop:
                return tuple(out), stop
        out.append((i, "gr"+step+s))  # right reservation
    return tuple(out), endpoint


def instrument(w, slots, table, step, copy):
    # Separate implementation on gap lists. The copy stops BEFORE the
    # first new mark. A token follows the emissions of a p stop only.
    out, order, firsts = [], [], []
    for piece, key in w:
        if key not in slots:
            out.append((piece, key))
            continue
        index = slots[key]
        if index not in order:
            order.append(index)
            names, end = table[tuple(order)]
            for site in names:
                if site in firsts:
                    continue
                firsts.append(site)
                if site[0] == "#":
                    if copy:
                        return tuple(out)
                else:
                    out.append((piece, site+step))
            if end:
                if end == "p":
                    out.append((piece, "t"+step))
                break
        out.append((piece, "gr"+step+key))
    return tuple(out)


def merged(word, mapping):
    return tuple(dict.fromkeys((i, mapping.get(s, s)) for i, s in word))


def subset_test(raw, w, a, rng, stats):
    # Use arbitrary subsets of the ordered gaps at a boundary. Mix within
    # each sort by minima. A live token must itself be included in the test.
    names = sorted({s for _, s in w+a})
    mapping = {s: s[0]+str(rng.randrange(2)) for s in names}
    real, copy = merged(w, mapping), merged(a, mapping)
    assert prefix(real, copy) or prefix(copy, real)
    if until_mark(raw) != raw:
        assert prefix(copy, merged(visible(until_mark(raw)), mapping))
        assert not has_token(copy)
    keep = {v for v in mapping.values() if v[0] == "t" or rng.randrange(2)}
    shown = tuple(z for z in real if z[1] in keep)
    chosen = tuple(z for z in copy if z[1] in keep)
    if shown == chosen:
        stats["equal demands"] += 1
        if has_token(w):
            assert until_mark(raw) == raw
            stats["clear with pin"] += 1
        elif until_mark(raw) != raw:
            early = merged(visible(until_mark(raw)), mapping)
            assert prefix(shown, tuple(z for z in early if z[1] in keep))
            stats["clear by cut"] += 1
    stats["prefix tests"] += 1


BLOCKS = ((), ("gA",), ("#X",), ("gA", "#X", "gB"), ("gB", "gA"))
PREFIXES = ((0,), (1,), (0, 1), (1, 0))


def comparisons():
    rng = Random(210033)
    stats = Counter()
    for run in range(2500):
        # Two pieces can show the same name. Start the copy exactly.
        raw = ((0, "gx"), (0, "gy"), (1, "gy"), (1, "gx"))
        w = a = raw
        endpoint = "b"
        for j in range(5):
            tag = str(j)
            old = sorted({s for _, s in w if s[0] == "g"})
            slots = {s: rng.randrange(2) for s in old if rng.randrange(3)}
            table = {k: (rng.choice(BLOCKS), rng.choice(("", "", "b", "p")))
                     for k in PREFIXES}
            before = has_token(w)
            raw, endpoint = physical(raw, endpoint, slots, table, tag)
            w = instrument(w, slots, table, tag, False)
            a = instrument(a, slots, table, tag, True)
            if before and (not has_token(w) or w[-1][1] == "t"+tag):
                stats["earlier pin replaced"] += 1
            assert tuple(x for x in w if x[1][0] != "t") == visible(raw)
            assert has_token(w) == (endpoint == "p")
            assert not has_token(w[:-1])
            assert a == (w if until_mark(raw) == raw else visible(until_mark(raw)))
            subset_test(raw, w, a, rng, stats)
            # Each prefix of the instrumented word can be retained.
            # Retain all preceding marks and drop the physical suffix.
            for k in range(len(w)+1):
                stops = [h for h, (_, s) in enumerate(raw) if s[0] != "#"]
                short = raw[:stops[k]] if k < len(stops) else raw
                assert visible(short) == tuple(x for x in w[:k] if x[1][0] != "t")
                # The copy can be longer or shorter than the real word.
                for cut in {0, len(a), rng.randrange(len(a)+1)}:
                    subset_test(short, w[:k], a[:cut], rng, stats)
    print("five successive scans", dict(sorted(stats.items())))
    assert min(stats.values()) > 0 and len(stats) == 5


def supports():
    # Candidate minima from all seven nonempty supports of three real
    # readers, or none. Presence on a protected track is union, including
    # for points which have lost all their real readings.
    kinds = [("g", i) for i in range(8)]+[("t", i) for i in range(8)]
    kinds.append(("d", 0))
    stats = Counter()
    for triple in product(kinds, repeat=3):
        g = e = w = 0
        special = False
        for kind, readers in triple:
            w |= readers
            if kind == "g":
                g |= readers
            if kind == "t":
                e |= readers
            special |= kind == "d"
        real_tag = any(k in "gd" for k, _ in triple)
        pin_tag = any(k in "td" for k, _ in triple)
        if real_tag and not pin_tag:
            assert w == g and not special
        if pin_tag and not real_tag:
            assert w == e and not special
        stats["minima"] += 1
        if not special and pin_tag and w & ~e:
            assert real_tag
            stats["false pins if genuine tag ignored"] += 1
        if not special and real_tag and w & ~g:
            assert pin_tag
            stats["false placements if token tag ignored"] += 1
    print("three readers", dict(stats))
    assert min(stats.values()) > 0 and len(stats) == 3


def controls():
    # A mark is last just before p. A demand of all genuine gaps
    # alone can agree on the prefix copy and on the real word.
    w = ((0, "gx"),)
    table = {(0,): (("gA", "#X"), "p")}
    real = instrument(w, {"gx": 0}, table, "0", False)
    copy = instrument(w, {"gx": 0}, table, "0", True)
    assert real == copy+((0, "t0"),)
    raw, end = physical(w, "b", {"gx": 0}, table, "0")
    assert len(until_mark(raw)) < len(raw) and end == "p"
    # A second stop at the preceding gap removes the mark and replaces
    # the token. The right reservation at that stop does not survive.
    table = {(1,): ((), "p")}
    fresh = instrument(real, {"gA0": 1}, table, "1", False)
    assert fresh == instrument(copy, {"gA0": 1}, table, "1", True)
    assert fresh == ((0, "t1"),)
    # Lifting can change which copy carries a final token. It cannot
    # combine evidence from two separate histories. At one call the first
    # active slot differs on the two words. Either word can stop first.
    scenarios = Counter()
    for r in product("pb", repeat=4):
        rows = (w+((0, "gy"),), ((0, "gy"),)+w)
        table = {(0,): (("gA",), r[0]), (1,): (("gA",), r[1])}
        first = [instrument(row, {"gx": 0, "gy": 1}, table, "0", False)
                 for row in rows]
        for bit in (0, 1):
            table2 = {(0,): ((), r[2+bit])}
            # A real placement is shared, with a separate response per reader.
            first[bit] = instrument(first[bit], {"gA0": 0}, table2, "1", False)
        assert [has_token(t) for t in first] == [x == "p" for x in r[2:]]
        scenarios[tuple(map(has_token, first))] += 1
    assert len(scenarios) == 4 and set(scenarios.values()) == {4}
    print("endpoint controls", dict(scenarios))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("type", nargs="?")
    parser.add_argument("--r", type=int)
    args = parser.parse_args()
    if args.type is not None:
        try:
            budget(args.type, args.r)
        except ValueError as exc:
            parser.error(str(exc))
    elif args.r is not None:
        parser.error("supply a type before --r")
    elif __debug__:
        numbers()
        supports()
        controls()
        comparisons()
    else:
        raise RuntimeError("run without -O")
