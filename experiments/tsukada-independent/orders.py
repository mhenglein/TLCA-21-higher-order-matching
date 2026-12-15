"""All pairs of visit orders for one fixed physical encoding, via bit sets."""
from itertools import combinations, permutations
from math import factorial

from attacks import candidate, failures, length_labels, length_order, length_visit, skew


def direct(orders):
    """Second count. Filter each list separately before crossing them."""
    def inversions(w):
        return {(x, y) for x, y in combinations(w, 2) if x > y}
    # Source 1 is the final physical source, so its second scan has no cutoff.
    # The three separator positions must precede it in U. Upper zero 3 and
    # one or both of the lower zeros 5 and 7 must follow it.
    choices = []
    for u in orders:
        head = set(u[:u.index(1)])
        if {2, 4, 6} <= head and 3 not in head and not {5, 7} <= head:
            choices.append((u, inversions(u)))
    for v in orders:
        if v[0] != 0:  # Starting at 1 leaves source 0 with an empty scan.
            continue
        if v.index(3) < v.index(2) or [i for i in v if i >= 4] != [4, 5, 6, 7]:
            continue
        pre = set(v[1:v.index(1)])
        vi = inversions(v)
        for u, ui in choices:
            gap = pre.intersection(u[u.index(0)+1:])
            if 2 in gap and gap & {4, 6} and not gap & {3, 5, 7}:
                yield v, u, (not vi <= ui) + 2 * (not ui <= vi)


def before_masks(orders):
    # Bit j stands for one entire second permutation U.
    masks = {(x, y): bytearray(len(orders) // 8) for x, y in combinations(length_order, 2)}
    for j, order in enumerate(orders):
        for x, y in combinations(order, 2):
            if x < y:
                masks[x, y][j // 8] |= 1 << (j % 8)
    return {pair: int.from_bytes(bits, "little") for pair, bits in masks.items()}


def passes(v, before, all_u):
    # These particular labels already obey every Next row. O = R = physical.
    # The first element is a source. Each track must keep its order in V.
    tracks = ((2, 3), (4, 5, 6, 7))
    if v[0] not in (0, 1) or any(tuple(i for i in v if i in t) != t for t in tracks):
        return None
    ok = all_u
    for x in (0, 1):
        # At x=0 stop at source 1. At x=1 there is no further source.
        visible = v[:v.index(1)] if x == 0 else v
        for track in tracks:
            witness = 0
            for y in track:
                if y in visible:
                    # In U, x must precede y. The characters are # for
                    # even sites, 0 for odd sites, on both tracks and sources.
                    if y % 2 != x:
                        ok &= ~before[x, y]
                    witness |= before[x, y]
            ok &= witness
    vu = uv = all_u
    for (x, y), bits in before.items():
        if v.index(y) < v.index(x):
            vu &= ~bits  # inversion in V must be present in U, row 31
        else:
            uv &= bits   # inversion in U must be present in V, row 32
    return ok, vu, uv


def enumerate_pairs():
    orders = list(permutations(length_order))
    assert len(orders) == factorial(8)
    all_u = (1 << len(orders)) - 1
    before = before_masks(orders)
    eligible = 0
    counts = [0] * 4
    pairs = set()
    first = [None] * 4
    for v in orders:
        result = passes(v, before, all_u)
        if result is None:
            continue
        eligible += 1
        ok, vu, uv = result
        assert (vu & uv) == 1 << orders.index(v)
        if v == tuple(length_visit):
            bit = 1 << orders.index(tuple(skew))
            assert ok & vu & bit and not uv & bit
        for j, mask in enumerate((ok & vu & uv, ok & uv & ~vu, ok & vu & ~uv, ok & ~vu & ~uv)):
            counts[j] += mask.bit_count()
            while mask:
                bit = mask & -mask
                u = orders[bit.bit_length() - 1]
                if first[j] is None:
                    first[j] = (v, u)
                pairs.add((v, u, j))
                mask ^= bit
    assert eligible == 210
    assert set(direct(orders)) == pairs
    print(len(orders) ** 2, "ordered pairs;", eligible, "first permutations survive first/ord")
    for ignored, count, pair in zip(("none", "31", "32", "31+32"), counts, first):
        print("exact failure set", ignored, count, "first", pair)
    assert counts == [0, 0, 1102, 966]
    return sorted(pairs)


if __name__ == "__main__":
    pairs = enumerate_pairs()
    for v, u, j in pairs:
        term = candidate("length", length_labels, (length_order, v, u, length_order))
        assert list(failures("length", term)) == ([32] if j == 2 else [31, 32])
    print(len(pairs), "surviving pairs rechecked as terms")
