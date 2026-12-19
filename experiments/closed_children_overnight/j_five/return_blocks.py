"""A physical test of the several-block construction at a return.

Local word tables, not a claim about realization by lambda terms. Python 3.9+.
Repeated occurrences of one index are ignored only by the physical scan.
The reference calculation builds the requested blocks from one original run.
"""
from collections import defaultdict
from itertools import permutations, product
from random import Random


# First track ends, two pass with a reversal, last track is exterior.
TRACKS = "tlre"
FIRST = dict(t="gAavhCc", l="gAavhCc", r="hCcvgaA", e="vacghAC")
ACTIVE = "acdfsz"
# Upper-case entries are passive. T is the end token.
PRIMARY = dict(t="v", l="g", r="g", e="h")


def scan(words, indices, step, i):
    """On actual parts, no region or desired-order information."""
    seen = {}
    for w, word in words.items():
        keys, out = [], []
        for part in word:
            if part not in indices:
                out.append(part)
                continue
            a = indices[part]
            if a in keys:
                continue
            keys.append(a)
            if step == "birth":
                assert a == "x"
                emit = FIRST[w]
            else:
                emit = "dN" if PRIMARY[w] == a else ""
                emit += {"g": "f", "v": "zQ", "h": "s"}[a]
            out.extend((i, b) for b in emit)
            if step == "stop" and w == "t" and a == "v":
                out.append((i, "T"))
                break
        words[w] = out
        seen[w] = "".join(keys)
    return seen


def split(words, part, pieces):
    for word in words.values():
        if part in word:
            k = word.index(part)
            word[k:k+1] = pieces


def run(words, i, spare=None):
    inputs = {(i, "x"): "x"}
    if spare:
        inputs[spare] = "x"
    first = scan(words, inputs, "birth", i)
    # Reserve both edges and one unused part per input for a restart.
    for a in "gvh":
        parts = [(i, a+"*"), (i, a)]
        if a == "v":
            parts = [(i, "<")] + parts + [(i, ">")]
        split(words, (i, a), parts)
    lists = scan(words, {(i, a): a for a in "gvh"}, "stop", i)
    assert all(first[w] == "x" and lists[w] == seq
               for w, seq in (("l", "gvh"), ("r", "hvg"), ("e", "vgh")))
    assert (first["t"], lists["t"]) in (("x", "gv"), ("", ""))
    return first, lists


def single():
    words = {w: [(0, "x")] for w in TRACKS}
    run(words, 0)
    return {w: "".join(a for _, a in word if a in ACTIVE or a.isupper())
            for w, word in words.items()}


def build(m, wrong=False):
    # m visible blocks, a supplier and the turning copy.
    c = m+1
    e = c+m+1
    outside = tuple(range(e+1, e+1+m))
    ext_spare = outside[-1]+1
    ids = list(range(ext_spare+1))
    orders = {w: ids for w in "lr"}
    orders["t"] = [0]  # entry clip, through the first copy
    orders["e"] = list(outside) + [ext_spare] + list(range(e, -1, -1))
    words = {w: [(j, "x") for j in js] for w, js in orders.items()}
    for j in ids:
        spare = None
        if 1 <= j <= e:
            spare = (j-1, "<" if j <= c else ">")
        first, _ = run(words, j, spare)
        assert (first["t"] == "x") == (j <= c)
    # C blocks have reverse time order. Using the first visible C for a spare
    # (wrong=True) can steal a requested first before all the C blocks.
    left, right = c-1, e if wrong else c+1
    places = {(j, a+"*"): a for j in (left, right, ext_spare) for a in "gh"}
    places.update({(j, "v*"): "v" for j in (c, ext_spare)})
    lists = scan(words, places, "stop", "new")
    assert lists == dict(t="gv", l="gvh", r="hvg", e="vgh")
    assert words["t"][-1] == ("new", "T")
    # Consecutive parts of the new d and z. These share one order per gap.
    for a in "dz":
        split(words, ("new", a), [("new", a, j) for j in range(m)])
    # Name the different sources of input blocks in their *visible* order.
    return words, (tuple(range(m)), tuple(range(e, e-m, -1)), outside)


def allocated(m, blocks, orders):
    """Group actual positions by the one common future filling."""
    give = {}
    for source, seq in zip(blocks, orders[:3]):
        for i, j in zip(source, seq):
            for a in ACTIVE:
                give[i, a] = (a, j)
    for a, seq in zip("dz", orders[3:]):
        for i, j in enumerate(seq):
            give["new", a, i] = (a, j)
    return give


def observe(words, give):
    # Only the first of a physical passive family is used at a boundary.
    display, incidence, duplicates = {}, defaultdict(set), 0
    for w, word in words.items():
        seen = []
        for part in word:
            mark = part[1]
            if mark.isupper():
                dest = mark
            elif part in give:
                dest = give[part]
                incidence[dest].add(w)
            else:
                continue
            if dest not in seen:
                seen.append(dest)
            elif not isinstance(dest, str):
                duplicates += 1
        display[w] = seen
    return display, dict(incidence), duplicates


def reference(solo, orders):
    """Independent product of the designated A, M, C and exterior lists."""
    pa, pc, pe, pd, pz = orders
    expected = {}
    for w, full in solo.items():
        if w == "e":
            spec = [(full, pe)]
        else:
            first = full.index("d" if w == "t" else "z")
            last = full.index("T" if w == "t" else "Q") + 1
            middle = [(a, pd if a == "d" else pz) for a in full[first:last]]
            spec = [(full[:first], pa)] + middle + [(full[last:], pc)]
        virtual = [a if a.isupper() else (a, j)
                   for piece, order in spec for j in order for a in piece]
        expected[w] = list(dict.fromkeys(virtual))
    return expected


def upper(words, give, want, m):
    # A further operation acts on the firsts in *joined* pieces, with
    # a many-to-one map. Check the trigger piece, not just the support.
    for whole in ("rtle", "elt", "tlr"):
        for offset in range(3):
            idx = {x: (j + offset*ACTIVE.index(a)) % (m+1)
                   for x in set(give.values()) for a, j in [x]}
            physical = {}
            for w in whole:
                for p in words[w]:
                    if p in give:
                        physical.setdefault(idx[give[p]], w)
            logical = {}
            for w in whole:
                for x in want[w]:
                    if not isinstance(x, str):
                        logical.setdefault(idx[x], w)
            assert list(physical.items()) == list(logical.items())


def test():
    solo = single()
    assert solo == dict(t="fAadNzQT", l="dNfAazQsCc",
                        r="sCczQdNfaA", e="zQacfdNsAC")
    total = losses = fails = joins = 0
    rng = Random(845)
    for m in (1, 2, 3, 5):
        words, blocks = build(m)
        bad, bad_blocks = build(m, True)
        seq = list(permutations(range(m)))
        trials = (product(seq, repeat=5) if m <= 2 else
                  (tuple(rng.choice(seq) for _ in range(5)) for _ in range(96)))
        for orders in trials:
            want = reference(solo, orders)
            give = allocated(m, blocks, orders)
            have, costs, n = observe(words, give)
            assert have == want, (m, orders, have, want)
            assert costs == {x: {w for w, stream in want.items() if x in stream}
                             for x in set(give.values())}
            upper(words, give, want, m)
            joins += 9
            losses += n
            total += 1
            # Compare all reserved parts, including the passive N at g.
            failures = observe(bad, allocated(m, bad_blocks, orders))[0]
            fails += failures != want
    print(total, "orders,", losses, "losing active readings,", joins,
          "upper comparisons,", fails, "detected misplaced restart blocks")
    assert (total, fails, losses, joins) == (225, 224, 34986, 2025)


if __name__ == "__main__":
    test()
