"""Saved references under later identifications. Python 3.9+."""
from collections import Counter
from itertools import permutations, product


def reduced(s):
    # q is the reserved reference, l, r are later gaps identified with q.
    return "".join(dict.fromkeys(s.translate(str.maketrans("lr", "qq"))))


def split_control():
    # First q can move to a later-born alias on the other side of a placement.
    before = "lbqm"
    assert reduced(before) == "qbm"
    assert reduced(before).split("b")[1] == "m"
    assert reduced(before.replace("b", "z")) == "qzm"
    print("after identifying l with q in lbqm, q and m can straddle b")


def updated():
    # m and q are an adjacent reserved block before taking a minimum.
    # A fresh scan can put new names at b, or stop there. It must not place
    # an index inside that reserved block. A join repeats whole lists.
    counts = Counter()
    for order in permutations(("qm", "l", "r", "b", "s")):
        w = "".join(order)
        if "q" in reduced(w).split("b")[0] and "m" in reduced(w).split("b")[1]:
            counts["straddling"] += 1
        for replacement in ("", "z", "zy", None):
            def scan(word):
                if replacement is None:
                    return word.split("b")[0] + "z"
                return word.replace("b", replacement)

            physical = scan(w)
            displayed = scan(reduced(w))
            assert reduced(physical) == displayed
            for cut in range(len(physical)+1):
                kept = physical[:cut]
                abstract = reduced(kept)
                assert displayed.startswith(abstract)
                for name in ("", "sq", "qs", "s"):
                    for route in (("A",), ("B", "A"), ("B", "A", "B", "A")):
                        appearances = [abstract if x == "A" else name for x in route]
                        word = "".join(appearances)
                        off = 0
                        refs = []
                        for part, origin in zip(appearances, route):
                            if origin == "A" and "q" in part:
                                refs.append(off + part.index("q"))
                            off += len(part)
                        for pos, x in enumerate(word):
                            if x == "m":
                                assert any(r < pos for r in refs)
                        child_ok = not refs or ("s" in word and word.index("s") < min(refs))
                        actual_ok = "m" not in word or ("s" in word and word.index("s") < word.index("m"))
                        assert not child_ok or actual_ok
                        counts["comparisons"] += 1
                        counts["retained"] += "m" in word
                        counts["strictly stronger"] += actual_ok and not child_ok
                        counts["payment"] += child_ok and "m" in word
    assert all(counts[k] for k in ("straddling", "strictly stronger", "payment"))
    print("through scan, cut, whole-word copy", dict(counts))


if __name__ == "__main__":
    split_control()
    updated()
