"""Scoped tests for first-debt prefixes with repeated pieces. Python 3.9+."""
from collections import Counter
from itertools import product

DEBTS = "#@"
NEW = "!?"


def pieces(word):
    return tuple((i, x) for i, part in enumerate(word) for x in part)


def earliest(positions):
    """First per pair. Intervening old or new marks have no free positions."""
    return tuple(dict.fromkeys((i, x) for i, x in positions if x not in DEBTS + NEW))


def cut(w, debt):
    for i, (_, x) in enumerate(w):
        if x in debt:
            return w[:i]
    return w


def names(w):
    return {x for _, x in w}


def is_prefix(w, v):
    return w == v[:len(w)]


def direct(w, slots, blocks, stop):
    # Scan a physical concatenation, including duplicate names after identification.
    seen = set()
    fresh = set()
    out = []
    for piece, x in w:
        if x not in slots:
            out.append((piece, x))
            continue
        i = slots[x]
        if i in seen:
            continue
        seen.add(i)
        for a in blocks[i]:
            if a not in fresh:
                out.append((piece, a))
                fresh.add(a)
        if i == stop:
            break
    return tuple(out)


def prefix_scan(p, slots, blocks, stop, birth):
    # Use just the first selected position of each index, and stop independently.
    first = {}
    for offset, (_, x) in enumerate(p):
        if x in slots:
            first.setdefault(slots[x], offset)
    answer = []
    made = ""
    for offset, (piece, x) in enumerate(p):
        if x not in slots:
            answer.append((piece, x))
        elif first[slots[x]] == offset:
            for a in blocks[slots[x]]:
                if a == birth:
                    return tuple(answer)
                if a not in made:
                    made += a
                    if a not in NEW:
                        answer.append((piece, a))
            if slots[x] == stop:
                break
    return tuple(answer)


def minimal():
    # A later occurrence has no independent first in the concatenation.
    w = pieces(("x", "#x"))
    p = earliest(cut(w, "#"))
    assert names(p) == names(earliest(w))
    assert p != earliest(w)
    assert set(earliest(w)) - set(p) == {(1, "x")}
    print("name-only comparison misses (1, x) in x | #x")


def check(one, origin, assignment, blocks, stop, debt, count):
    s = NEW[DEBTS.index(debt)]
    real = direct(one, assignment, blocks, stop)
    old = earliest(cut(origin, debt))
    display = earliest(real)
    target = earliest(cut(real, debt + s))
    for q in range(len(old) + 1):
        p = prefix_scan(old[:q], assignment, blocks, stop, s)
        assert is_prefix(display, p) or is_prefix(p, display)
        if len(cut(real, debt + s)) < len(real):
            assert is_prefix(p, target)
        count["prefix comparisons"] += 1
        count["long copy"] += len(p) > len(display)
        if set(p) <= set(display):
            assert is_prefix(p, display)
            count["eligible"] += 1
            if set(display) <= set(p):
                assert target == display == p
                count["clear"] += 1
            elif names(display) <= names(p) and target != display:
                count["unsafe name-only clears"] += 1

    # Coverage when the physical cut is copied on the prefix input as well.
    exact = earliest(cut(one, debt))
    assert prefix_scan(exact, assignment, blocks, stop, s) == target
    count["exact"] += 1

def updates():
    stats = Counter()
    cases = [("a", "#a@b"), ("b@a", "a#b"), ("a#", "b@", "ab"),
             ("ab", "#ba", "@a"), ("a", "@", "#b"), ("", "ab", "a")]
    blocks = [("z!u", "?z"), ("u?", "!v"), ("", "u!v?"), ("!u?", "z")]
    for parts in cases:
        for image in product("xy", repeat=2):
            rename = dict(zip("ab", image))
            all_items = tuple((i, rename.get(a, a)) for i, a in pieces(parts))
            for length in range(len(all_items)+1):
                one = all_items[:length]
                for charges in product((None, 0, 1), repeat=2):
                    slots = {x: i for x, i in zip("xy", charges) if i is not None}
                    for b, stop, debt in product(blocks, (None, 0, 1), DEBTS):
                        check(one, all_items, slots, b, stop, debt, stats)
    assert min(stats.values()) > 0 and stats["unsafe name-only clears"]
    print("ordered prefix tests", dict(stats))


def simultaneous():
    stats = Counter()
    for left, right in product(("x#", "xy", "#x@", "yx@", "x@y", ""),
                               ("#x", "y@x", "x#y", "x@", "@yx", "")):
        w = pieces((left, right))
        # Only demanded positions count. They share one choice across pieces.
        for keep in ((), ("x",), ("y",), ("x", "y")):
            kept = tuple((i, x) for i, x in w if x in DEBTS or x in keep)
            display = earliest(kept)
            clear = ""
            for debt in DEBTS:
                if set(display) <= set(earliest(cut(kept, debt))):
                    clear += debt
            after = cut(kept, clear)
            assert earliest(after) == display and not names(after).intersection(clear)
            for plan in product("01-", repeat=2):
                assign = dict(zip("xy", plan))
                direct_ok = True
                for pos, (_, x) in enumerate(after):
                    if x in DEBTS:
                        slot = str(DEBTS.index(x))
                        direct_ok &= slot in {assign.get(a) for _, a in after[:pos]}
                on_prefix = all(d not in names(after) or str(j) in
                                {assign[a] for _, a in earliest(cut(after, d))}
                                for j, d in enumerate(DEBTS))
                assert direct_ok == on_prefix
                stats["joint"] += 1
                stats["two cleared"] += len(clear) == 2
    print("one selection across pieces", dict(stats))


if __name__ == "__main__":
    minimal()
    updates()
    simultaneous()
