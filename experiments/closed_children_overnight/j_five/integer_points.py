"""Finite controls for integer_points.md, Python 3.9+, standard library."""
from itertools import product, permutations


def fixed_range(dim, size, strict=False, extra=False):
    """Keys of A at time 1. B at time 2 must itself have its suppliers."""
    active = set(product(range(size), repeat=dim))
    rounds = [len(active)]
    while active:
        # s is supplied by a guard of a current A. When required, x
        # must use the w of a current A strictly earlier on all tracks.
        possible_s = {s for s in active if not extra or any(
            all(a < b for a, b in zip(x, s)) for x in active)}
        keep = {m for m in active if any(
            all(a + strict <= b for a, b in zip(s, m)) for s in possible_s)}
        if active == keep:
            break
        active = keep
        rounds.append(len(active))
    return active, rounds


def records():
    count = 0
    for dim, size, strict, extra in product((1, 2, 3), range(1, 5), range(2), range(2)):
        fixed, sizes = fixed_range(dim, size, strict, extra)
        assert bool(fixed) == (not strict and not extra)
        assert sizes[0] == size**dim
        if dim == 1 and strict + extra == 1:
            assert sizes == list(range(size, -1, -1))
        if dim == 2 and size == 2 and fixed:
            assert {(0, 1), (1, 0)} <= fixed
        count += 1
    print(count, "bounded record checks")


def place(words, at, fresh):
    """Insert in a common order at each old gap and read first indices."""
    tracks = []
    for word in words:
        out = []
        seen = set()
        for g in word:
            # The unused piece is kept after each selection.
            for s in at.get(g, ()):
                if s not in seen:
                    out.extend(fresh[s])
                    seen.add(s)
            out.append(g)
        tracks.append(out)
    return tracks


def cross():
    rows = (['a1', 'a2', 'b1', 'b2', 'd'], ['b1', 'b2', 'a1', 'a2', 'd'])
    for i, a, b in [('1', 'a1', 'b2'), ('2', 'a2', 'b1')]:
        rows = place(rows, {a: 'r', b: 'r'}, {'r': ['G'+i, 'm'+i, 'w'+i]})
    assert [[g for g in row if g.startswith('w')] for row in rows] == [
        ['w1', 'w2'], ['w2', 'w1']]
    rows = place(rows, {'G1': 's', 'G2': 's'}, {'s': ['paid']})
    assert all(row.index('paid') < min(row.index('m1'), row.index('m2')) for row in rows)
    print("two crossing outputs in opposite orders, both marks paid")


def one_marker():
    words = (['a'],)
    out, = place(words, {'a': 'r'}, {'r': ['w', 'G', 'm']})
    charged, = place([out], {'w': 'x', 'G': 's'}, {'x': ['x'], 's': ['s']})
    assert charged.index('x') < charged.index('s') < charged.index('m')
    print("physical witness lost without the first guard test")


def test_guards():
    # On two tracks order three indices in three coordinate groups.
    # Place three distinct guard/mark pairs independently on both tracks.
    # An assigned s is never physically late across *different* keys.
    choices = []
    for order in permutations('xyz'):
        for ties in product((0, 1, 2), repeat=3):
            # 0 places the guard before the indexed placement at equality.
            # 1 puts it just after it. 2 puts it one key later.
            groups = [[] for _ in range(4)]
            for slot in 'xyz':
                i = order.index(slot)
                case = ties['xyz'.index(slot)]
                if case == 0:
                    groups[i] += ['G'+slot, 'm'+slot]
                groups[i].append('p'+slot)
                if case == 1:
                    groups[i] += ['G'+slot, 'm'+slot]
                if case == 2:
                    groups[i+1] += ['G'+slot, 'm'+slot]
            keys = {g: i for i, group in enumerate(groups) for g in group}
            choices.append((order, [g for group in groups for g in group], keys))

    def activate(pair, fix):
        arg = {'p'+s: s for s in 'xyz'}
        arg.update({'G'+s: s for s in fix})
        rows = place([row for _, row, _ in pair], arg, {s: [s] for s in 'xyz'})
        for row, (order, _, keys) in zip(rows, pair):
            assert tuple(g for g in row if g in 'xyz') == order
            for s in 'xyz':
                at = row[row.index(s)+1]
                assert at in ('p'+s, 'G'+s) and keys[at] == keys['p'+s]
        return {s for s in 'xyz' if any(row.index(s) > row.index('m'+s) for row in rows)}

    seen = moved = several = 0
    for pair in product(choices, repeat=2):
        fix = activate(pair, ())
        assert not activate(pair, fix)
        seen += 1
        moved += bool(fix)
        several += len(fix) >= 2
    print(seen, "two-track payments,", moved, "need repair,", several, "need several")


if __name__ == "__main__":
    records()
    cross()
    one_marker()
    test_guards()
