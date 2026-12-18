"""Finite controls for order_copies.md, Python 3.9+."""
from itertools import combinations, permutations, product
from random import Random


def interleave(lines, blocks, rows):
    """One family. Return the reassembled lines and covering row ids.

    A point carries (copy, site) on its own line. A row carries its
    original id and all k sites within one copy. Blocks partition its
    coordinates. Ignore empty lines not used by this family.
    """
    b = len(blocks)
    k = sum(map(len, blocks))
    assert b and rows
    where = [{p: j for j, p in enumerate(line)} for line in lines]
    cut = [min(where[i][sites[block[-1]]] for _, sites in rows)
           for i, block in enumerate(blocks)]
    pieces = []
    leaders = set()
    copies = 0
    for i, block in enumerate(blocks):
        # Copy i has a special split on just this block.
        xl = lines[:i]+[lines[i][:cut[i]+1], lines[i][cut[i]+1:]]+lines[i+1:]
        low = set()
        cross = {}
        for name, sites in rows:
            n = sum(where[i][sites[q]] <= cut[i] for q in block)
            if n == len(block):
                low.add((0, name))
            elif n:
                cross.setdefault(n, set()).add(name)
        assert low
        count = 1
        expanded = [[(0, p) for p in line] for line in xl]
        for n, names in cross.items():
            bs = blocks[:i] + [block[:n], block[n:]] + blocks[i+1:]
            current = [((c, name), tuple((c, p) for p in sites))
                       for c in range(count) for name, sites in rows if name in names]
            updated, winner = interleave(expanded, bs, current)
            # Embed returned columns of whole old copies with a new id.
            expanded, column = [], {}
            for line in updated:
                new = []
                for a, (c, p) in line:
                    col = column.setdefault((a, c), len(column))
                    new.append((col, p))
                expanded.append(new)
            low = {(col, v) for (a, c), col in column.items()
                   for prev, v in low if prev == c}
            low.update((column[a, c], v) for a, (c, v) in winner)
            count = len(column)
        pieces.append([[(c+copies, p) for c, p in line] for line in expanded])
        leaders.update((c+copies, v) for c, v in low)
        copies += count
    final = []
    for i in range(b):
        line = pieces[i][i].copy()
        for z in range(1, b):
            j = (i+z) % b
            line += pieces[j][i+(j<i)]
        line += pieces[i][i+1]
        final.append(line)
    assert len(final) == b and b <= k
    return final, leaders


def check(lines, blocks, values):
    out, cover = interleave(lines, blocks, list(enumerate(values)))
    ids = {c for c, _ in out[0]}
    pos = []
    for line, new in zip(lines, out):
        sub = {c: [] for c in ids}
        for c, p in new:
            sub[c].append(p)
        assert all(old == line for old in sub.values())
        pos.append({p: j for j, p in enumerate(new)})

    def row(c, name):
        return tuple(pos[t][c, values[name][j]]
                     for t, b in enumerate(blocks) for j in b)
    ref = {q: row(*q) for q in sorted(cover)}
    for c, i in product(ids, range(len(values))):
        curr = row(c, i)
        assert (c, i) in ref or any(
            all(a < b for a, b in zip(w, curr)) for w in ref.values())
    return len(ids), len(ref), len(ids)*len(values)


def controls():
    # All orders of two readers. The reverse forces all old demands
    # to be incomparable. The columns now cover by strict position.
    count = 0
    for n in range(1, 8):
        x = list(range(n))
        for y in permutations(x):
            a, b, c = check([x, x], [[0], [1]], list(zip(x, y)))
            assert (a, b, c) == (2, 2, 2*n)
            count += 1
    print(count, "two-line permutations, two covering demands apiece")

    # Repeated coordinates on one line, all triples on four points,
    # all 3-element subsets. Include two unused positions as well.
    points = [tuple(sorted(a)) for a in product(range(4), repeat=3)]
    count = total = 0
    for rows in combinations(sorted(set(points)), 3):
        _, _, n = check([list(range(6))], [[0, 1, 2]], rows)
        count += 1
        total += n
    print(count, "one-line families,", total, "covered rows")

    r = Random(211219)
    count = total = largest = 0
    for k, sizes in [(3, [1, 2]), (4, [1, 1, 2]), (4, [2, 2]),
                     (5, [1, 2, 2]), (7, [1]*7)]:
        layouts = [list(range(18)) for _ in sizes]
        blocks = []
        offset = 0
        for z in sizes:
            blocks.append(list(range(offset, offset+z)))
            offset += z
        assert offset == k
        for _ in range(100):
            values = [sum((sorted(r.choices(line, k=z))
                           for line, z in zip(layouts, sizes)), [])
                      for _ in range(r.randrange(4, 16))]
            a, _, c = check(layouts, blocks, values)
            count += 1
            total += c
            largest = max(largest, a)
    print(count, "mixed families,", total, "covered rows, at most",
          largest, "copies in a control")


if __name__ == '__main__':
    controls()
