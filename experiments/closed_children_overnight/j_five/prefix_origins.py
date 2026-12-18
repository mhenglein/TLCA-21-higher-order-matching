"""Checks of old prefixes in one interval of order-five-j.tex. Python 3.9+.

The left calculation carries real separators. The right one forgets
them and tags each reading by its entrance entry on that word. These
are finite tests of transport. They do not implement the interval closure.
"""
from collections import Counter
from itertools import permutations, product
from random import Random


def first_per_piece(word):
    kept = set()
    for p, x in word:
        if (p, x) not in kept:
            kept.add((p, x))
            yield p, x


def visible(word):
    return tuple((p, x) for p, x in word if x >= 0)


def opaque(word, label):
    out = []
    for p, x in word:
        if x == label:
            break
        if x >= 0:
            out.append((p, x))
    return tuple(out)


def display(groups, ends):
    physical, plain = [], []
    for e, (p, names) in enumerate(groups):
        for i, stop in enumerate(ends):
            if stop == e:
                physical.append((p, -i-1))
        physical.extend((p, x) for x in names)
        plain.extend((p, x, e) for x in names)
    for i, stop in enumerate(ends):
        if stop == len(groups):
            physical.append((groups[-1][0], -i-1))
    return tuple(physical), tuple(plain)


def check(physical, bare, ends, stats):
    pairs = tuple((p, x) for p, x, _ in bare)
    assert visible(physical) == pairs == tuple(first_per_piece(pairs))
    assert all(u[2] <= v[2] for u, v in zip(bare, bare[1:]))
    for i, cut in enumerate(ends):
        old = opaque(physical, -i-1)
        assert old == tuple((p, x) for p, x, e in bare if e < cut)
        stats["prefix checks"] += 1
        stats["interior"] += 0 < len(old) < len(bare)
        stats["lost separator"] += len(old) == len(bare) and all(
            x != -i-1 for p, x in physical)


def replace(physical, bare, replacements, stats):
    # Several letters may have common descendants. The old mark is
    # inert. At a common name only the first occurrence per piece wins.
    full = tuple(first_per_piece((p, y) for p, x in physical
                                 for y in replacements.get(x, (x,))))
    keep = {}
    for p, x, e in bare:
        for y in replacements.get(x, (x,)):
            if (p, y) in keep and keep[p, y] != e:
                stats["minima at distinct origins"] += 1
            keep.setdefault((p, y), e)
    return full, tuple((p, y, e) for (p, y), e in keep.items())


def scan(physical, bare, slots, table, stats):
    # A table depends on the prefix of first indices seen so far.
    # Unselected letters and old marks pass unchanged.
    out = []
    seen = ()
    fresh = set()
    for p, x in physical:
        if x not in slots:
            out.append((p, x))
        elif slots[x] not in seen:
            seen += (slots[x],)
            emit, stop = table[seen]
            for name in emit:
                if name in fresh:
                    stats["repeated emission"] += 1
                else:
                    out.append((p, name))
                    fresh.add(name)
            if stop:
                stats["stops"] += 1
                break

    # Independent computation from the earliest source of each index
    # and the earliest block mentioning each name.
    at = {}
    for j, (_, x, _) in enumerate(bare):
        if x in slots:
            at.setdefault(slots[x], j)
    order = sorted(at, key=at.get)
    events = {}
    by = {}
    length = len(bare)
    for j, i in enumerate(order):
        pos = at[i]
        block, end = table[tuple(order[:j+1])]
        events[pos] = block
        for y in block:
            by.setdefault(y, pos)
        if end:
            length = pos+1
            break
    tagged = []
    for j, (p, x, e) in enumerate(bare[:length]):
        if x not in slots:
            tagged.append((p, x, e))
        elif j in events:
            tagged.extend((p, y, e) for y in events[j] if by[y] == j)
    return tuple(out), tuple(tagged)


def exhaustive():
    stats = Counter()
    # a,b in one piece, a,c in a later one, including ties of
    # entrance entry and all three kinds of relative order.
    for left, right in product(permutations((0, 1)), permutations((0, 2))):
        for together in product((True, False), repeat=2):
            groups = []
            for i, pair in enumerate((left, right)):
                groups.extend([(i, pair)] if together[i] else [(i, (x,)) for x in pair])
            cuts = tuple(range(len(groups)+1))
            p, q = display(groups, cuts)
            for picks in product((None, 0, 1), repeat=3):
                slots = {x: i for x, i in enumerate(picks) if i is not None}
                for stop in (None, 0, 1):
                    table = {s: ((3+s[-1], 5), s[-1] == stop)
                             for n in (1, 2) for s in permutations((0, 1), n)}
                    a, b = scan(p, q, slots, table, stats)
                    check(a, b, cuts, stats)
                    for c in range(len(a)+1):
                        sub = a[:c]
                        # A physical cut can pass just some of the markers
                        # without changing the list of surviving gaps.
                        check(sub, b[:len(visible(sub))], cuts, stats)
                        stats["cuts"] += 1
                    stats["scans"] += 1
    print("two pieces", dict(stats))


def histories():
    rng = Random(210529)
    stats = Counter()
    for _ in range(600):
        active = []
        for _ in range(2):
            groups = []
            for p in range(rng.randint(1, 3)):
                seq = rng.sample(range(8), rng.randint(3, 8))
                k = rng.randint(1, len(seq)-1)
                groups.extend([(p, seq[:k]), (p, seq[k:])])
            ends = [rng.randrange(len(groups)+1) for _ in range(5)]
            active.append((*display(groups, ends), ends))
        words = active + active  # a frozen copy of each
        new_id = 8
        for _ in range(7):
            names = sorted({x for _, bare, _ in words for _, x, _ in bare})
            # Expand and merge freely, using the same list at every reading.
            pool = range(new_id, new_id+10)
            new_id += len(pool)
            replacements = {x: tuple(rng.sample(pool, rng.randrange(4)))
                            for x in names if rng.randrange(3) == 0}
            slots = {x: rng.randrange(3) for x in names+list(pool) if rng.randrange(3) == 0}
            for j, (physical, bare, ends) in enumerate(words):
                p, q = replace(physical, bare, replacements, stats)
                check(p, q, ends, stats)
                if j < 2:
                    table = {s: (rng.sample(range(new_id, new_id+5), rng.randint(1, 3)),
                                 rng.randrange(4) == 0)
                             for n in (1, 2, 3) for s in permutations(range(3), n)}
                    p, q = scan(p, q, slots, table, stats)
                    if rng.randrange(6) == 0:
                        p = p[:rng.randrange(len(p)+1)]
                        q = q[:len(visible(p))]
                    stats["active steps"] += 1
                else:
                    # A selection consumes its used part and emits nothing
                    # in an earlier snapshot.
                    p = tuple((i, x) for i, x in p if x not in slots)
                    q = tuple(row for row in q if row[1] not in slots)
                    stats["saved steps"] += 1
                check(p, q, ends, stats)
                words[j] = (p, q, ends)
            new_id += 5
    assert stats["stops"] and stats["minima at distinct origins"]
    assert stats["repeated emission"]
    print("old labels", dict(stats))


def priorities():
    # Three common regions, three copies in independently chosen block
    # orders. Each region has one order across all its readers. There are
    # two tracks with opposite region orders and different interior orders.
    stats = Counter()
    for ranks in product(list(permutations(range(3))), repeat=3):
        for idx in (0, 1):
            original = ([(0, (0, 1)), (0, (2, 3)), (0, (4, 5))] if idx == 0 else
                        [(0, (4, 5)), (0, (3, 2)), (0, (1, 0))])
            ends = (0, 1, 2, 3)
            p, q = display(original, ends)
            expanded = [(piece, [x+10*i for i in ranks[names[0]//2] for x in names])
                        for piece, names in original]
            a, b = display(expanded, ends)
            # One insertion per copy, at one of the same three regions,
            # giving new output 6. One track may lose a suffix.
            for region in range(3):
                slot = 2*region
                for stop in (False, True):
                    r, s = scan(p, q, {slot: 0}, {(0,): ((6,), stop)}, stats)
                    u, v = a, b
                    # When stopping, only the leading copy retains the
                    # end region. Clip to it before the three calls.
                    if stop:
                        e = next(k for k, (_, names) in enumerate(original) if slot in names)
                        k = (e*6)+2
                        u = u[:next(j for j, (_, x) in enumerate(u)
                                    if x >= 0 and len(visible(u[:j+1])) == k)+1]
                        v = v[:k]
                    for i in range(3):
                        u, v = scan(u, v, {slot+10*i: 0},
                                    {(0,): ((6+10*i,), stop)}, stats)
                    u, v = replace(u, v, {x+10*i: (x,) for x in range(7)
                                          for i in range(3)}, stats)
                    check(u, v, ends, stats)
                    assert v == s
                    assert all(opaque(u, -e-1) == opaque(r, -e-1) for e in ends)
                    stats["projected"] += 1
    print("priority projections", dict(stats))


def negative():
    # Moving one use to a different entry can leave exactly the same
    # unlabelled answer while changing the old prefix.
    left, right = ((0, 8), (0, -1)), ((0, -1), (0, 8))
    assert visible(left) == visible(right) and opaque(left, -1) != opaque(right, -1)
    # A new marker can be born between two emissions at a single entry.
    block = ((0, 5), (0, -1), (0, 6))
    assert opaque(block, -1) == ((0, 5),)
    assert opaque(block, -1) not in [(), visible(block)]
    print("two limits: moving entries, new birth inside a block")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    exhaustive()
    histories()
    priorities()
    negative()
