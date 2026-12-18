"""Checks of the entrance cut and matching of older prefix copies. Python 3.9+."""
from collections import Counter
from itertools import product
from random import Random

LABELS = {"#", "@"}


def first(items):
    return tuple(dict.fromkeys(items))


def prefix(a, b):
    return a == b[:len(a)]


def names(word):
    return {x for _, x in word}


def until(word, drops):
    for pos, (_, x) in enumerate(word):
        if x in drops:
            return word[:pos]
    return word


def local_step(w, step, slots, plan, clip):
    # Use first indices across the whole word, carrying the original piece.
    # Every old placement occurrence has the same reserved after-part on all
    # its pieces. A fresh emission at a stop precedes loss of that after-part.
    full_list = first(slots[x] for _, x in w if x in slots)
    out = []
    used = ()
    post = set()
    for piece, name in w:
        if name not in slots:
            out.append((piece, name))
            continue
        index = slots[name]
        if index not in used:
            used += (index,)
            tag, stop = plan[used]
            if tag not in post:
                post.add(tag)
                # g is a guard, m a new mark, k a gap after the mark.
                out.extend((piece, (x, step, tag)) for x in "gmk")
            if stop:
                break
        out.append((piece, ("r", step, name)))
    return tuple(out[:clip]), full_list


def plans(rng):
    return {p: (rng.randrange(3), rng.randrange(9) == 0)
            for n in (1, 2, 3) for p in product(range(3), repeat=n)
            if len(set(p)) == n}


def entrance_cases():
    rng = Random(210081)
    stats = Counter()
    for _ in range(1400):
        rows = []
        for reader in range(3):
            w = []
            for i in range(rng.randint(1, 3)):
                w.extend((i, x) for x in rng.sample(range(5), rng.randint(1, 5)))
            for label in sorted(LABELS):
                at = rng.randint(0, len(w))
                piece = w[min(at, len(w)-1)][0]
                w.insert(at, (piece, label))
            rows.append(tuple(w))
        start = rows[:]
        history = []
        available = list(range(5))
        for t in range(rng.randint(1, 6)):
            slots = {g: rng.randrange(3) for g in
                     rng.sample(available, rng.randint(1, min(len(available), 4)))}
            # Include also new sites with no remaining ordered readings.
            available = [g for g in available if g not in slots]
            available += [(x, t, a) for a in range(3) for x in "gk"]
            updates = []
            for j, w in enumerate(rows):
                plan = plans(rng)
                if j == 0:  # a protected reader, no shortening
                    plan = {p: (tag, False) for p, (tag, _) in plan.items()}
                clip = None if j == 0 or rng.randrange(3) else rng.randrange(len(w) + 3)
                result, observed = local_step(w, t, slots, plan, clip)
                updates.append((t, slots, plan, clip, observed, result))
                rows[j] = result
            history.append(updates)

        replay = []
        for w, final in zip(start, rows):
            cleared = LABELS - names(final)
            replay.append(until(w, cleared))
            stats["initial cuts"] += bool(cleared)
            stats["two cleared"] += len(cleared) == 2

        for layer in history:
            for j, (t, slots, plan, clip, full, old_result) in enumerate(layer):
                shorter, observed = local_step(replay[j], t, slots, plan, clip)
                assert prefix(observed, full)
                assert prefix(shorter, old_result)
                if j == 0:
                    assert observed == full and shorter == old_result
                replay[j] = shorter
                stats["reader steps"] += 1
                stats["proper first lists"] += len(observed) < len(full)
                stats["surviving reservations"] += sum(
                    isinstance(x, tuple) and x[0] == "r" for _, x in shorter)
        assert rows == replay
        stats["equal final words"] += len(rows)
    print("entrance cuts", dict(stats))

def intersect(w, p):
    return tuple(r for r in p if r in set(w))


def track_cases():
    stats = Counter()
    for lengths in product((1, 2, 3), repeat=3):
        word = tuple((i, x) for i, n in enumerate(lengths) for x in "abc"[:n])
        for replacement in product(("x", "y", ""), repeat=3):
            table = dict(zip("abc", replacement))

            def image(positions):
                return first((i, table[x]) for i, x in positions if table[x])

            for a, b in product(range(len(word) + 1), repeat=2):
                w, p = word[:a], word[:b]
                out = intersect(w, p)
                assert prefix(out, w) and prefix(out, p)
                assert image(out) == intersect(image(w), image(p))
                stats["intersection"] += 1
                if a != b and image(w) == image(p):
                    stats["hidden disagreement"] += 1
                if image(w) == image(p) and any(
                    (i, x) not in p for i, x in w if not table[x]):
                    stats["clear can fail after adding a spare"] += 1
    print("per-piece minima", dict(stats))


def control():
    # Requesting only x hides the late part y. Making y a new reservation
    # afterwards would violate the older filter if no new cut was made.
    word = ((0, "x"), (0, "#"), (0, "y"))
    p = until(word, {"#"})
    assert p == tuple(t for t in word if t[1] == "x")
    assert p != tuple(t for t in word if t[1] in ("x", "y"))
    assert names(p) == {"x"}
    print("x # y: clearing on x alone does not preserve a later demand for y")


if __name__ == "__main__":
    control()
    entrance_cases()
    track_cases()
