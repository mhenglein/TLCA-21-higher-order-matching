"""Orders at an insertion, Sections 20 and 21. Python 3.9+.

The marks x and y are passive. c is an unused gap demanded afterwards.
The lists can include later copies. This tests the order calculation
under the lift hypotheses, not the construction of arbitrary lifts.
"""
from collections import Counter, defaultdict
from itertools import product


def first(word):
    return ''.join(dict.fromkeys(word))


def orders():
    groups = defaultdict(list)
    for n in (3, 4, 5):
        for row in product("cxy", repeat=n):
            if len(set(row)) == 3:
                word = ''.join(row)
                groups[first(word)].append(word)
    return groups


def insertion(stats):
    for wanted, rows in orders().items():
        for a, d in product(rows, repeat=2):
            before, after = a.split("c", 1)
            # Retain a spare just before D at the first c. The cut
            # on an ending reader can discard the remainder of A.
            for suffix in (after, ""):
                installed = before + "c" + d + suffix
                assert first(installed) == wanted
                stats["central"] += 1
            # On an exterior the own D group is first. The A spare
            # stays in A. Both groups have the order of this exterior,
            # possibly quite different from the central reader.
            assert first(d + a) == wanted
            stats["exterior"] += 1
            short = d.replace("c", "")
            assert first(short) == wanted.replace("c", "")
            if first(short + a) != wanted:
                stats["omitted_c"] += 1
            # If the ending reader lost c, there is no insertion there.
            assert first(before) == wanted.split("c")[0]
            stats["lost"] += 1
    assert first("x" + "cx") == "xc" != first("cx")
    assert first("cx" + "cx") == "cx"


def mixed(stats):
    # All three rows have the same mixed pattern. Solve on I in A
    # and on J in D. Use the same source order within both runs on
    # each reader. Different readers can see different orders.
    # A classification at a lost c is always 'earlier'.
    rows = ("xyz", "xzy", "yxz", "yzx", "zxy", "zyx")
    for pattern in product("IJ-", repeat=3):
        if 'J' not in pattern or set(pattern) == {'J'}:
            continue
        for rank in product(rows, repeat=3):
            installed = []
            for i, (side, row) in enumerate(zip(pattern, rank)):
                # Source names are the same in A,D. Copies may lose
                # the later suffix on an I reader and all of D at '-'.
                a = [name+"A" for name in row]
                d = [name+"D" for name in row]
                if side == 'J':
                    # D leading. Allow some of A to disappear at the cut.
                    placed = d + a[:i+1]
                elif side == 'I':
                    placed = a + d
                else:
                    placed = a
                installed.append(placed)
            for origin, name in product("AD", "xyz"):
                # Take the original name itself as a projection answer
                # if the projection has no smaller common representative.
                side = "I-" if origin == 'A' else 'J'
                candidates = [
                    z for z in "xyz" if all(r.index(z) <= r.index(name)
                                            for s, r in zip(pattern, rank) if s in side)
                ]
                chosen = candidates[0]
                for row in installed:
                    if name+origin in row:
                        i = row.index(name+origin)
                        assert any(v[0] == chosen for v in row[:i+1])
                stats["one_identity"] += 1
                stats["changed"] += int(chosen != name)


if __name__ == "__main__":
    counts = Counter()
    insertion(counts)
    mixed(counts)
    assert counts["omitted_c"] and counts["changed"]
    print(dict(sorted(counts.items())))
