"""One copied word through both directions of Theorem 22.3.

The input and probes are abstract word data. This does not assert
that particular lambda terms generate these data. Python 3.9+.
"""
from collections import Counter


def run(cut, replay, omit=None, wrong_exit=False, show=False):
    # The earlier inclusion has left list s g m and right list h.
    # The join also copies s g m twice. The cut is *after* this test.
    before = "sgmsgm"[:cut]
    # Each string in 'pieces' is one appearance of the common filling
    # through the cut. a,A are positions in g. b,B,C are in s.
    # q is the spare before A. Each placed index has its own part of h.
    has_g = "g" in before
    s = ("bBC" if replay else "b") if has_g else ""
    g = "aqA" if replay else "a"
    pieces = [w.replace("s", s).replace("g", g)
              for w in (before[:3], before[3:])]
    # Active marks survive loss of their last reading.
    debts = {"m": ("red", {"left"})}
    if replay:
        # Original calls a,b make no payments. A is the new root for m.
        # B is the root for n and C pays the further mark N made by A.
        plan = (("a", ""), ("b", ""), ("A", "m"), ("B", "n"), ("C", "N"))
    else:
        plan = (("a", "m"), ("b", "n"))

    free = set(s + g)
    rights = set(s + g) - {"q"}
    if omit in rights:
        rights.remove(omit)
    unused = None
    if omit == "both":
        assert not has_g
        # m is hidden, but a payment with no placements loses its old bit.
        unused = "A" if replay else "a"
    for receiver, mark in plan:
        if omit == "last" and receiver == plan[-1][0]:
            continue
        red = receiver in "aA"
        kind = "red" if red else "blue"
        # Same local number in each call. Never pool the right witnesses.
        charged = set()
        skip = receiver == unused
        if receiver in free and not skip:
            charged.add("left")
            free.remove(receiver)
        if receiver in rights and not (wrong_exit or skip):
            charged.add("right")
            rights.remove(receiver)
        if "left" in charged and "right" not in charged:
            return "unmatched cost"
        word = ''.join(pieces)
        if mark:
            eligible, required = debts.pop(mark)
            assert eligible == kind
            if not required <= charged:
                return "missing placement"
            if mark in word:
                if receiver not in word[:word.index(mark)]:
                    return "not earlier"
            if receiver == "C" and "q" in word:
                assert receiver in word[:word.index("q")]
        # First triggers are computed on the whole concatenation.
        fresh = "n" if receiver == "a" else "N"
        fired, new = False, []
        for part in pieces:
            out = ""
            for symbol in part:
                if symbol == receiver:
                    if red and not fired:
                        out += fresh
                    fired = True
                elif symbol != mark:
                    out += symbol
            new.append(out)
        pieces = new
        if red:
            debts[fresh] = ("blue", set())
        if show:
            print(receiver, '|'.join(pieces), sorted(debts))
        if receiver == "b" and replay:
            # Read the two root prefixes on the saved display.
            saved = ''.join(pieces)
            if "m" in saved:
                assert "A" in saved[:saved.index("m")]
            if "n" in saved:
                assert "B" in saved[:saved.index("n")]
            assert all(x in free for x in ("q", "A"))
    if debts:
        return "unpaid site"
    assert not rights and not (free - {"q"})
    assert all(not (set(w) - {"q"}) for w in pieces)
    return "paid"


if __name__ == "__main__":
    counts = Counter()
    for i in range(7):
        for replay in (False, True):
            assert run(i, replay) == "paid"
            assert run(i, replay, wrong_exit=True) == "unmatched cost"
            assert run(i, replay, omit="last") == "unpaid site"
            counts["valid"] += 1
            if i < 2:
                assert run(i, replay, omit="both") == "missing placement"
                counts["invisible_last"] += 1
            for target in (("aAbBC" if replay else "ab") if i >= 2
                           else ("aA" if replay else "a")):
                assert run(i, replay, omit=target) == "unmatched cost"
                counts["missing_right"] += 1
    run(6, True, show=True)
    print(dict(sorted(counts.items())))
