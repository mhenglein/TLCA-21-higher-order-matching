"""Compare physical gap parts with their firsts, on live and saved pieces.

Local word operations from the draft at J. Python 3.9+, no dependencies.
Each (name, serial) is one constituent, possibly read in several pieces.
Case distinguishes active gaps from passive marks. No mark is selected.
"""
from collections import Counter
from itertools import chain
from random import Random


def firsts(pieces):
    return [list(dict.fromkeys(x for x, _ in p)) for p in pieces]


def unions(cost):
    out = {}
    for (name, _), bits in cost.items():
        out[name] = out.get(name, 0) | bits
    return out


def restrict(pieces, n):
    """Clip the physical word at first number n in piece order."""
    left, out = n, []
    for p in pieces:
        seen, keep = set(), []
        for x, j in p:
            if not left:
                break
            keep.append((x, j))
            if x not in seen:
                seen.add(x)
                left -= 1
        out.append(keep)
    assert left == 0
    return out


def virtual_prefix(pieces, n):
    out = []
    for p in pieces:
        out.append(p[:n])
        n = max(0, n-len(p))
    return out


def parts(x):
    # Split a gap, and give b and c one common continuation.
    return {"a": ("a0", "a1"), "b": ("d",), "c": ("d",)}.get(x, (x,))


def split(pieces):
    return [[(y, j) for x, j in p for y in parts(x)] for p in pieces]


def abstract_split(pieces):
    return [list(dict.fromkeys(y for x in p for y in parts(x))) for p in pieces]


def table(i):
    # One output is shared by both indices. It only fires once per word.
    return ("g"+str(i), "S", "M"+str(i))


def physical(pieces, cost, placement, stop):
    used, emitted, events, out = set(), set(), [], []
    # Even a part that loses its only reading still contributes its bits.
    charges = {}
    for key, bits in cost.items():
        if key[0] in placement:
            i = placement[key[0]]
            charges[i] = charges.get(i, 0) | bits
    done = False
    for h, p in enumerate(pieces):
        word = []
        out.append(word)
        for x, j in p:
            if done:
                break
            if x not in placement:
                word.append((x, j))
                continue
            i = placement[x]
            if i in used:
                continue
            used.add(i)
            events.append((i, h))
            for y in table(i):
                if y not in emitted:
                    word.append((y, -1))
                    emitted.add(y)
            if stop == i:
                word.append(("T", -1))
                done = True
    return firsts(out), events, charges


def virtual(pieces, cost, placement, stop):
    # Locate the minimum over all placed keys, then insert at that position.
    out = [[] for _ in pieces]
    at = {}
    charges = {}
    for x, i in placement.items():
        charges[i] = charges.get(i, 0) | cost[x]
        points = [(h, p.index(x)) for h, p in enumerate(pieces) if x in p]
        if points:
            at[i] = min(points + ([at[i]] if i in at else []))
    cutoff = at.get(stop, (len(pieces), 0))
    events = [(i, h) for i, (h, j) in sorted(at.items(), key=lambda kv: kv[1])
              if (h, j) <= cutoff]
    for h, p in enumerate(pieces):
        for j, x in enumerate(p):
            if (h, j) > cutoff:
                break
            if x not in placement:
                out[h].append(x)
            elif at[placement[x]] == (h, j):
                for y in table(placement[x]):
                    if not any(y in q for q in out):
                        out[h].append(y)
                if (h, j) == cutoff:
                    out[h].append("T")
    return out, events, charges


def trial(rng, counts):
    # u has no ordered reading. It is still a genuine place for an index.
    cost = {(x, 4*k+j): rng.randrange(16) for k, x in enumerate("abceRQu")
            for j in range(1+rng.randrange(4))}
    source = [p for p in cost if p[0] != "u"]
    old = [rng.sample(source, rng.randrange(1, len(source)+1))
           for _ in range(rng.randrange(2, 5))]
    oldv = firsts(old)
    n = rng.randrange(1+sum(map(len, oldv)))
    live, view = restrict(old, n), virtual_prefix(oldv, n)
    assert firsts(live) == view
    assert all(len(a) <= len(b) for a, b in zip(live, old))
    if n == 0:
        counts["empty"] += 1
    # Keep the whole old snapshot. Subdivide and join the live pieces.
    full, fullv = split(old), abstract_split(oldv)
    order = rng.sample(range(len(live)), len(live))
    live, view = split(live), abstract_split(view)
    # Permuting individual pieces stress-tests retention of the snapshot.
    # Actual joins take whole contributing lists in their prescribed order.
    live, view = [live[i] for i in order], [view[i] for i in order]
    assert firsts(live) == view and firsts(full) == fullv
    data = {(y, j): b for (x, j), b in cost.items() for y in parts(x)}
    logical = unions(cost)
    logical["a0"] = logical["a1"] = logical.pop("a")
    logical["d"] = logical.pop("b") | logical.pop("c")
    assert unions(data) == logical
    placement = {"a0": 0, "d": 1, "e": rng.randrange(2), "u": rng.randrange(2)}
    # A later placement consumes also on a saved piece, without emissions.
    saved = [[v for v in p if v[0] not in placement] for p in full]
    assert firsts(saved) == [[x for x in p if x not in placement] for p in fullv]
    counts["saved"] += len(saved)
    for stop in (None, 0, 1):
        got = physical(live, data, placement, stop)
        assert got == virtual(view, logical, placement, stop)
        flat = list(chain.from_iterable(got[0]))
        if stop in dict(got[1]):
            assert flat[-1] == "T" and flat.count("T") == 1
            counts["ends"] += 1
        counts["scans"] += 1
        assert got[2][placement["u"]] & logical["u"] == logical["u"]


def controls():
    a, b, q = ("x", 0), ("x", 1), ("Q", 2)
    pieces = [[a, q, b], [b]]
    assert firsts(pieces) == [["x", "Q"], ["x"]]
    # A single first over the joined word loses the second piece.
    assert firsts([[a, q], []]) != firsts(pieces)
    # Restricting charges to the winner loses the only right-hand bit.
    assert unions({a: 1, b: 2}) == {"x": 3} and unions({a: 1})["x"] == 1
    # A cut through the later x has retained an unwanted Q.
    assert firsts(restrict(pieces, 1)) == [["x"], []] != firsts([pieces[0], []])


if __name__ == "__main__":
    controls()
    totals = Counter()
    r = Random(1243)
    for _ in range(640):
        trial(r, totals)
    assert totals["scans"] == 1920 and totals["empty"] and totals["ends"]
    print("640 displays,", dict(sorted(totals.items())), "three shortcuts rejected")
