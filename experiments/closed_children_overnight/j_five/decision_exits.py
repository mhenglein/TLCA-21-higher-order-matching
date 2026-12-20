"""Sections 19 and 22. Receivers, reservations and two calls at one exit.

Abstract scans with three first indices and one possible ordered mark.
All repetitions of a child word use the same sites. Python 3.9+.
"""
from collections import Counter
from itertools import combinations, product


def ancestor(parent, path):
    return path[:len(parent)] == parent


def available(receiver, birth):
    path, time = receiver
    where, when = birth
    return ancestor(path, where) and (path != where or when < time)


def scope(stats):
    # Each path names an interval occurrence in the same bounded tree.
    # Larger times are closer to the root. All slots have the same type
    # and directions. No costs. This tests scope alone.
    paths = ((), (0,), (1,), (0, 0), (0, 1))
    sites = list(product(paths, range(4)))
    for x, y, payer in product(sites, repeat=3):
        if not available(payer, x):
            continue
        if not available(payer, y):
            stats["invalid_raw_reuses"] += 1
        if x[0] == y[0]:
            new = (payer[0], 4)
            assert available(new, x) and available(new, y)
            stats["same_birth_interval"] += 1
            stats["late_birth"] += int(not available(payer, y))
    x, y, other = ((0,), 0), ((0,), 2), ((1,), 0)
    assert available(((0,), 1), x) and not available(((0,), 1), y)
    assert available(((0,), 4), y) and not available(((0,), 4), other)
    assert available(((), 4), y) and available(((), 4), other)


def placed(order):
    # Two members. Repeated uses of the middle index have no new response.
    for positions in combinations(range(8), 4):
        streams = [iter((order[0], 1, 1, order[2])) for _ in range(2)]
        w = []
        for i in range(8):
            member = int(i not in positions)
            w.append((member, next(streams[member]), i))
        yield w


def source(places, stop):
    # l,r are left and right residuals. g is a gap emitted at the first
    # placement. m is the original mark. b is the right reserve of its
    # actual payer at the private guard. Keep m passive for comparisons.
    seen, out = set(), []
    for i, slot, position in places:
        out.append(("l", i, slot, position))
        if (i, slot) not in seen:
            seen.add((i, slot))
            out.append(("g", i, slot, position))
            if slot == 1:
                out.extend((a, i, slot, position) for a in "bm")
            if slot == stop:
                break  # Whole word stops after the emissions.
        out.append(("r", i, slot, position))
    return out


def first(word, tag, member=None):
    found = {}
    for pos, token in enumerate(word):
        a, i, slot, _ = token
        if a == tag and (member is None or i == member):
            found.setdefault(slot, pos)
    return found


def copies(w, r, b, stats):
    # The earlier calculation used r after m. A new passing selection
    # puts its fresh mark M immediately after the spare q at r.
    q = ("q",) + r[1:]
    mark = ("M",) + r[1:]
    base = w[:w.index(r)] + [q, mark] + w[w.index(r)+1:]
    # A whole child list can be used twice after a join. A sibling can
    # already supply the paying slot on an earlier piece.
    sibling = [("s", 2, 0, 0)]
    for parts in ([base], [sibling, base], [base, sibling, base]):
        total = sum(map(len, parts))
        for cut in range(total + 1):
            seen = []
            for piece, part in enumerate(parts):
                for t in part[:max(0, cut-len(seen))]:
                    seen.append((piece, t))
            slot = next((j for j, (_, t) in enumerate(seen)
                         if t == b or t[0] == "s"), None)
            for j, (piece, name) in enumerate(seen):
                if name == q:
                    # Coverage of every reference on its own contributing piece.
                    assert slot is not None and slot < j
                    assert (piece, ("m",) + r[1:]) in seen[:j]
                    stats["right_comparisons"] += 1
                if name == mark:
                    # Soundness from the actual spare to the left of M.
                    assert (piece, q) in seen[:j]
                    assert slot is not None and slot < j
                    stats["left_comparisons"] += 1
            stats["joined_cuts"] += 1


def families(stats):
    seen_witnesses = set()
    for order in ((0, 1, 2), (2, 1, 0)):
        for places, stop in product(placed(order), (None, 0, 1, 2)):
            full = source(places, stop)
            for cut in range(len(full)+1):
                w = full[:cut]
                prefixes = [list(first(w, "r", i)) for i in (0, 1)]
                assert all(row == list(order[:len(row)]) for row in prefixes)
                union = first(w, "r")
                assert list(union) == max(prefixes, key=len)
                assert stop not in union
                stats["prefix_tests"] += 1
                stats["bad_left_replays"] += int(stop in first(w, "l"))
                if 1 not in union:
                    continue
                r = w[union[1]]
                assert first(w, "r", r[1])[1] == union[1]
                m, b = ("m",) + r[1:], ("b",) + r[1:]
                assert w.index(b) < w.index(m) < union[1]
                assert not any(x == r for x in w[:w.index(m)])
                stats["triggers"] += 1
                seen_witnesses.add((order, r[1]))
                if w[union[order[0]]][1] != r[1]:
                    stats["different_members"] += 1
                if cut == len(full):
                    copies(w, r, b, stats)
    assert len(seen_witnesses) == 4
    # With a spare on the right of M, a cut between M and the spare
    # leaves the debt and makes a test on the spare vacuous.
    bad = "Mq"[:1]
    assert "M" in bad and "q" not in bad


if __name__ == "__main__":
    counts = Counter()
    scope(counts)
    families(counts)
    assert all(counts[k] for k in ("late_birth", "different_members",
                                   "bad_left_replays", "left_comparisons"))
    print(dict(sorted(counts.items())))
