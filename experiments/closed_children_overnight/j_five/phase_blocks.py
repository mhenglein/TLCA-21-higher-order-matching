"""Physical check of the several-key construction in the J draft.

Three direct keys of the SAME call contribute to five different words.
Two words end in different children at different keys. Compare requested
block orders with individual placements, suffix losses and actual minima.
These are abstract word tables. Run with Python 3.9+ and -B.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random


# (pair number at each key, bit for reversed order of the two children)
TRACKS = {
    "a": ((0, 1, 2), 0),
    "b": ((1, 0, 2), 1),
    "c": ((2, 0, 1), 0),
    "d": ((0, 2, 1), 1),
    "e": ((1, 2, 0), 0),
}
ENDS = {"a": 0, "b": 1}
KEYS = range(3)
TERMINALS = {(0, 1), (1, 0)}  # key, actual child
EXT = 3


def children(w, k):
    p, swap = TRACKS[w]
    return (2*p[k] + swap, 2*p[k] + 1-swap)


def entries(m, seed, wrong=False):
    """Orders of actual first-selection sites, extra gap and own gaps."""
    rng = Random(seed)
    groups = {k: [(k, i) for i in range(m+1)] for k in KEYS}
    groups[EXT] = [(EXT, i) for i in range(m)]
    serial = sum(groups.values(), [])
    # The extra gap interleaves top positions in the prescribed order.
    central, stops = [], {}
    for k in KEYS:
        late = [j for j in groups if j != k]
        rng.shuffle(late)
        for group in [k] + late:
            # Copy zero leads on its own key. Suppliers there come later.
            inside = list(groups[group])
            if group == k and wrong:
                inside[0], inside[1] = inside[1], inside[0]
            for i in inside:
                central.append(("extra", i, k))
                if i == (k, 0):
                    stops[k] = len(central)
    own = [("own", i, k) for i in serial for k in KEYS]
    # On the exterior, order the blocks with ext first. For each projected
    # calculation use suffix suppliers ahead of its own copy zero.
    order = list(groups[EXT])
    for k in KEYS:
        order.extend(groups[k][1:] + [groups[k][0]])
    extra = [("extra", i, k) for i in serial for k in KEYS]
    initial = dict(a=central[:stops[0]], b=central[:stops[1]],
                   c=central+own, d=central+own,
                   e=[("own", i, k) for i in order for k in KEYS]+extra)
    # Actual order within each original direct-key block must be 0,1,2.
    for i in serial:
        ks = [k for _, j, k in central if i == j]
        assert ks == list(KEYS)
    return serial, initial


def first(words, i):
    """One activation with exactly two physical places per index."""
    for w, word in words.items():
        out, seen = [], []
        for x in word:
            if x[0] not in ("extra", "own") or x[1] != i:
                out.append(x)
                continue
            k = x[2]
            if k in seen:
                continue
            seen.append(k)
            left, right = children(w, k)
            out.extend((("slot", i, left), ("mark", i, k), ("slot", i, right)))
        assert seen == list(KEYS)[:len(seen)]
        if w not in ENDS:
            assert len(seen) == 3
        words[w] = out


def split(words, x, ys):
    for word in words.values():
        if x in word:
            i = word.index(x)
            word[i:i+1] = ys


def second(words, sub, i):
    """Actual winning sites, ignoring repeated indices only after the first."""
    seen_lists = {}
    for w, word in words.items():
        out, seen = [], []
        for x in word:
            if x not in sub:
                out.append(x)
                continue
            j = sub[x]
            if j in seen:
                continue
            seen.append(j)
            out.extend((("f", i, j), ("debt", i, j), ("g", i, j)))
            if w in ENDS and j == children(w, ENDS[w])[1]:
                out.append(("stop", i, -1))
                break
        want = [j for k in KEYS for j in children(w, k)]
        assert seen == want[:len(seen)], (i, w, seen, want)
        if w not in ENDS:
            assert seen == want
        words[w] = out
        seen_lists[w] = tuple(seen)
    return seen_lists


def demand(m, rng):
    result = {}
    for k in KEYS:
        for j in range(6):
            a = rng.sample(range(m), m)
            b = rng.sample(range(m), m) if (k, j) in TERMINALS else a
            result[k, j] = (a, b)
    result[EXT] = rng.sample(range(m), m)
    return result


def physical(m, request, seed, wrong=False):
    serial, words = entries(m, seed, wrong)
    give = {}
    for i in serial:
        first(words, i)
        k, n = i
        for j in range(6):
            reserve = []
            if k != EXT:
                if n == 0:
                    # Separate calculations in an arbitrary order per child.
                    its = request[k, j][0] if (k, j) not in TERMINALS else range(m)
                    reserve = [("middle", k, j, z) for z in its]
                else:
                    reserve = [("side", k, j, n-1)]
            split(words, ("slot", i, j), reserve + [("slot", i, j)])
        second(words, {("slot", i, j): j for j in range(6)}, i)
        if k == EXT:
            for j in range(6):
                for t in "fg":
                    give[t, i, j] = (t, j, request[EXT][n])
    hidden = 0
    for k in KEYS:
        for z in range(m):
            # Copy zero provides the middle. An extra earlier block supplies
            # the other readings in their own exterior order.
            sub = {(place, k, j, z): j for place in ("middle", "side")
                   for j in range(6)}
            i = ("suffix", k, z)
            lists = second(words, sub, i)
            hidden += sum(len(v) < 6 for v in lists.values())
            for j in range(6):
                for t, order in zip("fg", request[k, j]):
                    if (k, j) in TERMINALS:
                        if z == 0:
                            # The terminal activation cannot be repeated there.
                            # Subdivide each of its two fresh output gaps.
                            parts = [(t, i, j, y) for y in order]
                            split(words, (t, i, j), parts)
                            for p in parts:
                                give[p] = (t, j, p[-1])
                    else:
                        give[t, i, j] = (t, j, z)
    shown, actual, incidence = {}, {}, defaultdict(set)
    for w, word in words.items():
        assert all(x[0] not in ("extra", "own", "slot", "middle", "side")
                   for x in word)
        if w in ENDS:
            assert word[-1][0] == "stop"
        seen = {}
        for x in word:
            if x in give:
                target = give[x]
                incidence[target].add(w)
            elif x[0] in ("mark", "debt", "stop"):
                target = (x[0], x[2])
            else:
                continue  # surplus gap left empty
            seen.setdefault(target, None)
        shown[w], actual[w] = list(seen), word
    return shown, actual, dict(incidence), hidden


def logical(m, request):
    """Expand a forest, without using scans, physical places or spares."""
    def segment(w, k, ext=None):
        for h, j in enumerate(children(w, k)):
            if h:
                yield ("mark", k)
            if ext is not None:
                yield ("f", j, ext)
                yield ("debt", j)
                yield ("g", j, ext)
            elif (k, j) in TERMINALS:
                yield from (("f", j, r) for r in request[k, j][0])
                yield ("debt", j)
                yield from (("g", j, r) for r in request[k, j][1])
            else:
                for r in request[k, j][0]:
                    yield ("f", j, r)
                    yield ("debt", j)
                    yield ("g", j, r)
    result = {}
    for w in TRACKS:
        blocks = request[EXT] if w == "e" else [None]
        word = [p for r in blocks for k in range(ENDS.get(w, 2)+1)
                for p in segment(w, k, r)]
        if w in ENDS:
            word.append(("stop", -1))
        result[w] = list(dict.fromkeys(word))
    return result


def trial(m, r, seed):
    have, raw, incidence, count = physical(m, r, seed)
    want = logical(m, r)
    assert have == want, {w: (have[w], want[w]) for w in TRACKS if have[w] != want[w]}
    assert incidence == {x: {w for w, word in want.items() if x in word}
                         for w in want for x in want[w] if len(x) == 3}
    for w in TRACKS:
        old = [p for p in want[w] if len(p) == 2]
        counts = Counter((p[0], p[2]) for p in raw[w] if p[0] in ("mark", "debt"))
        assert all(counts[p] for p in old if p[0] != "stop")
    return count


def test():
    rng = Random(857)
    runs = hidden = 0
    for m in (1, 2, 3, 5):
        for i in range(32):
            r = demand(m, rng)
            hidden += trial(m, r, i)
            runs += 1
    # Every order of three copies on the exterior and the first
    # terminal gap, with the other orders fixed by each seeded request.
    for p, q in product(permutations(range(3)), repeat=2):
        r = demand(3, rng)
        r[EXT] = p
        r[0, 1] = (q, p)
        hidden += trial(3, r, 41)
        runs += 1
    # The wrong block leads at a terminal key. The physical selections
    # remain legal but the order of the demanded output is wrong.
    request = demand(2, Random(34))
    result = physical(2, request, 4, True)[0]
    target = logical(2, request)
    assert result["a"][0] == ("f", 0, 0) and target["a"][0] == ("f", 0, 1)
    assert {w for w in TRACKS if target[w] != result[w]} == set("abcd")
    print(runs, "joint demands,", runs*5, "word comparisons,", hidden,
          "short suffix selections, broken priority rejected")


if __name__ == "__main__":
    test()
