"""Transport a comparison through a join up to payment. Python 3.9+.

Small order examples. The two words have the same names. Either copy
of X can witness X before both Y's. The reservation R is supplied at
the payment layer, after the charge on each contributing list is set.
No test here asserts that a matching equation realizes these tables.
"""
from collections import Counter
from itertools import permutations, product
from random import Random


def first(p, tag):
    return next((j for j, x in enumerate(p) if x[0] == tag), len(p))


def change(p, rng):
    # A family has two potential descendants. Their firsts on this piece
    # preserve the old order. Extra descendants can be late or absent.
    keep, late = [], []
    for x in p:
        z = rng.randrange(2)
        keep.append(x+str(z))
        if rng.randrange(2):
            late.append(x+str(1-z))
        if late and rng.randrange(2):
            keep.append(late.pop(rng.randrange(len(late))))
    keep.extend(reversed(late))
    assert list(dict.fromkeys(x[:-1] for x in keep)) == list(p)
    return keep


def trial(p, q, rng, counts):
    left, right = change(p, rng), change(q, rng)
    if p[first(p, "X")] != q[first(q, "X")]:
        counts["different leaders"] += 1
    for a, b in [(left, right),
                 (left[:rng.randrange(len(left)+1)], right[:rng.randrange(len(right)+1)])]:
        # A charge for each contributing list, including when it disappears
        # on a later cut. Equal set and bit requirements at birth are fixed.
        cost = {s: {i for i, w in enumerate([a, b]) if any(x[0] == s for x in w)}
                for s in "XY"}
        assert cost["Y"] <= cost["X"]
        # Use each list once. The old slot for X has a winning reservation,
        # sometimes on a separate earlier piece without any X or Y.
        pieces = [a[:], b[:]]
        if rng.randrange(2):
            pieces.insert(0, ["R0"])
        else:
            j = next((h for h, w in enumerate(pieces) if first(w, "X") < len(w)), 0)
            k = first(pieces[j], "X")
            pieces[j].insert(rng.randrange(k+1), "R0")
        pieces[-1].append("R1")
        after = [change(w, rng) for w in pieces]
        whole = [x for w in after for x in w]
        tracks = [i for i, w in enumerate(after) for x in w]
        # The second change need only preserve firsts per physical name.
        # Check every final prefix, even one ending inside a family.
        for k in range(len(whole)+1):
            w = whole[:k]
            counts["prefixes"] += 1
            head = first(w, "Y")
            if head == k:
                counts["lost with charge"] += bool(cost["Y"])
                continue
            assert first(w, "X") < head
            # A single prefix before the first assigned Y must contain
            # an actual R. A later redundant R would not suffice.
            assert any(x[0] == "R" for x in w[:head])
            counts["visible"] += 1
            counts["earlier piece"] += tracks[first(w, "R")] < tracks[head]


def controls():
    # No one copy wins on both readers. Each reader can keep its winner.
    p = ("X0", "Y0", "X1")
    q = ("X1", "Y0", "X0")
    assert all(first(w, "X") < first(w, "Y") for w in (p[:2], q[:2]))
    assert not any(all(w.index(x) < w.index("Y0") for w in (p, q)) for x in ("X0", "X1"))
    # Removing a beginning instead of cutting a suffix breaks the argument.
    assert first(p[1:], "X") > first(p[1:], "Y")
    # A prior order on a whole word is insufficient for two separate uses.
    left, right = ["X0"], ["Y0"]
    assert first(left+right, "X") < first(left+right, "Y")
    assert first(right, "X") > first(right, "Y")


if __name__ == "__main__":
    controls()
    orders = [p for p in permutations(("X0", "X1", "Y0", "Y1", "Z"))
              if first(p, "X") < first(p, "Y")]
    assert len(orders) == 60
    totals = Counter()
    rng = Random(4161)
    for p, q in product(orders, repeat=2):
        trial(p, q, rng, totals)
    assert totals["different leaders"] == 1800
    assert 0 < totals["earlier piece"] < totals["visible"]
    assert totals["lost with charge"] > 0
    print("3600 original pairs, two changes per example,", dict(sorted(totals.items())))
