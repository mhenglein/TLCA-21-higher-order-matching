"""Finite tests of §§215 and 218. Run with Python 3 and no dependencies."""

from collections import Counter
from itertools import product


def tables(lengths):
    """Test every subset and Boolean table on a product of paths."""
    points = list(product(*(range(n) for n in lengths)))
    size, bound = len(points), max(lengths)
    adj = [[tuple(j for j, q in enumerate(points)
                  if p[:i] == q[:i] and p[i+1:] == q[i+1:]
                  and abs(p[i] - q[i]) == 1)
            for i in range(len(lengths))] for p in points]
    counts = Counter()
    for code in range(1 << size):
        bits = [(code >> j) & 1 for j in range(size)]
        sensitive = [{i for i, ns in enumerate(row)
                      if any(bits[j] != bits[k] for k in ns)}
                     for j, row in enumerate(adj)]
        if code:
            outgoing = max(len(ds) for ds, bit in zip(sensitive, bits) if bit)
            assert sum(bits) * bound**outgoing >= size
        s = max(map(len, sensitive))
        relevant = set().union(*sensitive)
        counts[s, len(relevant)] += 1
        if s == 0:
            assert not relevant and len(set(bits)) == 1
            continue
        for i in relevant:
            freq = sum(i in ds for ds in sensitive)
            assert freq * bound**(2*s - 1) >= 2 * size
        assert 2 * len(relevant) <= s * bound**(2*s - 1)
    assert sum(counts.values()) == 2**size
    print(lengths, "by sensitivity and support", dict(sorted(counts.items())))


def words():
    """Delete baseline x. A dependence on c in its class forces 3 switches."""
    # Use all binary output functions on words over c,y through length three.
    # Check the padding argument with arbitrary prefixes and suffixes.
    alpha = "cy"
    short = ["".join(p) for k in range(4) for p in product(alpha, repeat=k)]
    alphabet = {w: j for j, w in enumerate(short)}
    pairs = set()
    for a in short:
        for b in short:
            if len(a + b) > 2:
                continue
            baseline = (a + "xxx" + b).replace("x", "")
            pair = (alphabet[baseline], alphabet[a + "c" + b])
            for t in range(3):
                changed = (a + "x"*t + "c" + "x"*(2-t) + b).replace("x", "")
                assert alphabet[changed] == pair[1]
            pairs.add(pair)
    erased = 0
    for code in range(1 << len(short)):
        bits = [(code >> k) & 1 for k in range(len(short))]
        if any(bits[i] != bits[j] for i, j in pairs):
            continue
        assert all(bits[j] == bits[alphabet[w.replace("c", "")]]
                   for w, j in alphabet.items())
        erased += 1
    assert erased == 16  # free choices for empty, y, yy, yyy
    print(erased, "of", 2**len(short), "word tables pass the deletion test")


if __name__ == "__main__":
    tables((3, 2, 2))
    tables((4, 3))
    words()
