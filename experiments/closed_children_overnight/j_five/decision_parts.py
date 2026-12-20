"""Expand common fillings before interval coverage. Python 3.9+.

One scan with stops, per-piece copies, a surviving snapshot, invisible
historical costs and the two prefix copies for old and new marks.
Direct lists of physical placements versus one use per common gap.
Does not decide arbitrary intervals.
"""
from collections import Counter
from itertools import permutations, product


# Three slots. Physical a and b both take the filling of q. Likewise
# c and d take the filling of r. e has no ordered reading. A charge can
# survive even if its gap has lost the last real piece.
IMAGE = dict(a="q", b="q", c="r", d="r", e="t")
BITS = dict(a=1, b=4, c=8, d=0, e=2)
FILL = dict(q="010", r="21", t="01")
BEFORE, NEW = "#", "@"
# Sites g and @ can occur more than once in a probe calculation.
OUT = {"0": "g@j", "1": "kg", "2": "@l"}
MARKS = (BEFORE, NEW)
SAVED = ("db", "acb")


def joins(items):
    value = 0
    for x in items:
        value |= x
    return value


def before(parts, mark):
    out = []
    for part in parts:
        if mark in part:
            out.append(part[:part.index(mark)])
            break
        out.append(part)
    return tuple(out)


def image(physical):
    """A mark is passive. Keep the first name separately on each piece."""
    return tuple(''.join(dict.fromkeys(IMAGE.get(x, x) for x in w))
                 for w in physical)


def events(parts, physical):
    # A common subdivision into spare parts surrounding the placements.
    # A triple (source, number, index) identifies one physical placement.
    for i, part in enumerate(parts):
        for x in part:
            if x == BEFORE:
                yield i, BEFORE, None
                continue
            y = IMAGE[x] if physical else x
            for j, a in enumerate(FILL[y]):
                yield i, x + str(j), None
                yield i, (x, j, a), a
            yield i, x + str(len(FILL[y])), None


def all_placements(physical):
    return [site for _, site, a in events((IMAGE if physical else FILL,), physical)
            if a is not None]


def charges(places):
    unions = {}
    for x, _, a in places:
        bits = BITS[x] if x in BITS else joins(BITS[k] for k in BITS if IMAGE[k] == x)
        unions[a] = unions.get(a, 0) | bits
    return unions


def thin(places, tracks):
    """One first per piece, plus witnesses even on entirely invisible parts."""
    keep = set()
    for track in tracks:
        keys = set()
        for i, site, a in events(track, True):
            if a is not None and (i, a) not in keys:
                keys.add((i, a))
                keep.add(site)
    for a, bits in charges(places).items():
        for mask in (0, 1, 2, 4, 8):
            if mask == 0 or bits & mask:
                keep.add(next(p for p in places if p[2] == a and
                              (mask == 0 or BITS[p[0]] & mask)))
    return keep


def scan(parts, physical, stop, guard="", keep=None):
    out, seen, fresh = [], [], set()
    for i, site, a in events(parts, physical):
        if a is None:
            if site == guard:
                break
            out.append((i, site))
            continue
        if a in seen or (keep is not None and site not in keep):
            continue
        seen.append(a)
        for name in OUT[a]:
            if name == guard:
                return out, seen
            if name not in fresh:
                fresh.add(name)
                out.append((i, name))
        if a == stop:
            break
    return out, seen


def project(out):
    return list(dict.fromkeys((i, IMAGE.get(s[0], s[0]) + s[1:]) for i, s in out))


def check():
    count = Counter()
    all_parts = all_placements(True)
    assert charges(all_parts) == charges(all_placements(False)) == {"0": 7, "1": 15, "2": 8}
    # Historical bit 1 needs bit 2 at the very same slot. Only e has 2.
    for perm in permutations("abcd#"):
        for split, stop in product(range(6), ("", "0", "1", "2")):
            w = (perm[:split], perm[split:] + perm[:split//2])
            w = tuple(''.join(dict.fromkeys(piece)) for piece in w)
            p = before(w, BEFORE)
            keep = thin(all_parts, (w, p, SAVED))
            assert charges(keep) == charges(all_parts)
            count["placements_removed"] += len(all_parts) - len(keep)
            assert {a for x, _, a in keep if x == "e"} == {"0", "1"}
            no_hidden = charges([v for v in keep if v[0] != "e"])
            assert all(no_hidden[a] & 1 and not no_hidden[a] & 2 for a in "01")
            count["invisible_rights"] += 1
            for track, guard in ((w, ""), (p, ""), (w, NEW)):
                actual, indices = scan(track, True, stop, guard)
                one, slots = scan(image(track), False, stop, guard)
                assert project(actual) == one and indices == slots
                assert scan(track, True, stop, guard, keep) == (actual, indices)
                count["scans"] += 1
                if stop in indices:
                    count["stopping_slot_seen"] += 1
                # Move a physical clip to the firsts. Conversely every
                # abstract prefix is reached, including a cut inside a block.
                lengths = set()
                for k in range(len(actual)+1):
                    clipped = project(actual[:k])
                    assert clipped == one[:len(clipped)]
                    lengths.add(len(clipped))
                assert lengths == set(range(len(one)+1))
                count["physical_cuts"] += len(actual)+1
            real = scan(w, True, stop)[0]
            for mark in MARKS:
                track = p if mark == BEFORE else w
                prefix = scan(track, True, stop, NEW if mark == NEW else "")[0]
                assert prefix == real[:next((i for i, (_, s) in enumerate(real)
                                               if s == mark), len(real))]
                # Cut each independently, then check the filter for clearance.
                for x, y in product({len(real), len(real)//2},
                                    {len(prefix), len(prefix)//2}):
                    left = [k for k in project(prefix[:y]) if k[1] not in MARKS]
                    right = [k for k in project(real[:x]) if k[1] not in MARKS]
                    count["copy_comparisons"] += 1
                    m = min(len(left), len(right))
                    assert left[:m] == right[:m]
                    if set(left) == set(right):
                        assert left == right and all(k in project(prefix) for k in right)
                        count["clearances"] += 1
                    elif {s for _, s in left} == {s for _, s in right}:
                        count["false_flat_clearances"] += 1
    assert count["false_flat_clearances"] and count["placements_removed"]
    print(dict(sorted(count.items())))


if __name__ == "__main__":
    check()
