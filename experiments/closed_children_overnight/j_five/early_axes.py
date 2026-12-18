"""Comparisons for early_axes.md, Python 3.9+."""
from itertools import combinations, permutations, product
from random import Random


# A column is one copy of every input line. At each key we keep the
# original internal position of each row, separately on each reader.
# Each line uses ranks starting at zero. The assigned coordinate blocks
# partition 0..k-1 in order.
def cover(sizes, blocks, row):
    if len(sizes) > 1:
        return separate(sizes, blocks, row)
    k = len(blocks[0])
    if row[0][0][0] == row[0][-1][0]:
        first = min(r[0][0] for r in row)
        picks = [i for i, r in enumerate(row) if r[0][0] == first]
        minimal = {i for i in picks if not any(
            i != j and all(x <= y for x, y in zip(row[j], row[i])) and
            (row[j] != row[i] or j < i) for j in picks)}
        return [[list(range(sizes[0]))]], minimal

    c = min(q[-1][0] for q in row)
    chosen = {next(i for i, q in enumerate(row) if q[-1][0] == c)}
    zones = {}
    for i, q in enumerate(row):
        if q[0][0] > c:
            continue
        part = tuple((p > c)-(p < c)+1 for p, f in q)
        assert len(set(part)) >= 2
        zones.setdefault(part, []).append(i)
    full = [c, 1, sizes[0]-1-c]
    # Images of the old keys within the three parts. The whole layout
    # grows after every class, but old and unused positions are retained.
    images = [[list(range(size)) for size in full]]
    size = full[:]
    for part, group in zones.items():
        used = sorted(set(part))
        idx = [[j for j, x in enumerate(part) if x == h] for h in used]
        data, origin = [], []
        for img in images:
            for i in group:
                lifted = []
                for h, (q, f) in zip(part, row[i]):
                    lifted.append((img[h][q - sum(full[:h])], f))
                data.append(lifted)
                origin.append(i)
        change, keep = separate([size[j] for j in used], idx, data)
        chosen.update(origin[a] for a in keep)
        new = []
        for s, transform in enumerate(change):
            perm = [transform[used.index(h)] if h in used else
                    list(range(s*size[h], (s+1)*size[h])) for h in range(3)]
            new.extend([[[perm[h][q] for q in img[h]] for h in range(3)]
                        for img in images])
        images = new
        size = [z*len(change) for z in size]
    result = [[[sum(size[:h])+p for h in range(3) for p in x[h]]]
              for x in images]
    assert k >= 2
    return result, chosen


def separate(sizes, blocks, row):
    # Copy i first on line i. It can contain several copies, entirely
    # ahead of the other groups on that line.
    expanded, chosen = [], set()
    for i, fields in enumerate(blocks):
        smaller = [[q[j] for j in fields] for q in row]
        sub, take = cover([sizes[i]], [list(range(len(fields)))], smaller)
        chosen.update(take)
        expanded.append([z[0] for z in sub])
    result = []
    for i, group in enumerate(expanded):
        for j, position in enumerate(group):
            im = []
            for t, m in enumerate(sizes):
                if t == i:
                    im.append(position)
                    continue
                first = len(expanded[t])+sum(len(expanded[z])
                                              for z in range(i) if z != t)+j
                im.append(list(range(first*m, (first+1)*m)))
            result.append(im)
    return result, chosen


def verify(sizes, blocks, rows):
    images, chosen = cover(sizes, blocks, rows)
    for t, size in enumerate(sizes):
        assert all(sorted(col[t]) == col[t] for col in images)
        assert sorted(q for col in images for q in col[t]) == list(range(len(images)*size))
    dim = [t for t, b in enumerate(blocks) for _ in b]
    assert sum(blocks, []) == list(range(len(dim)))

    def pos(img, r):
        return [(img[t][q], f) for t, (q, f) in zip(dim, r)]

    def early(i):
        return [min(x) for x in zip(*(pos(img, rows[i]) for img in images))]

    lead = [early(i) for i in chosen]
    for img, r in product(images, rows):
        curr = pos(img, r)
        assert any(all(q <= p for q, p in zip(a, curr)) for a in lead)
    return len(images), len(chosen), len(images)*len(rows)


def controls():
    count = total = 0
    for n in range(1, 8):
        for y in permutations(range(n)):
            # Unbounded multiplicity at one key in each of two lines.
            rows = [[(0, i), (0, j)] for i, j in enumerate(y)]
            a, b, samples = verify([1, 1], [[0], [1]], rows)
            assert a == 2 and b <= 2
            count += 1
            total += samples
    print(count, "pairs of internal orders,", total, "rows")

    # One common line. Two different keys with arbitrary ties in either
    # coordinate across rows. Fine orders can be opposed in the same key.
    count = total = top = 0
    pairs = list(combinations(range(4), 2))
    for values in product(pairs, repeat=4):
        rows = [[(a, i), (b, -i)] for i, (a, b) in enumerate(values)]
        a, b, samples = verify([4], [[0, 1]], rows)
        assert a <= 8 and b <= len(rows)
        top = max(top, a)
        count += 1
        total += samples
    print(count, "families of pairs on one line,", total,
          "rows, largest number of copies", top)

    rng = Random(210058)
    checks = 0
    for _ in range(80):
        seq = [sorted(rng.sample(range(16), 2)) for _ in range(40)]
        rows = [[(a, i), (b, -i)] for i, (a, b) in enumerate(seq)]
        a, b, samples = verify([16], [[0, 1]], rows)
        # One choice through the first minimum and at most three
        # two-block patterns each requiring at most two originals.
        assert b <= 7
        checks += samples
    print(checks, "rows in 80 larger families with at most seven representatives")

    total = count = top = 0
    for blocks in ([[0, 1, 2]], [[0, 1], [2, 3]], [[0], [1], [2, 3, 4]],
                   [[0, 1, 2], [3, 4, 5], [6]]):
        for _ in range(60):
            # Within each line take a single weak order for all rows.
            groups = [sorted(rng.choices(range(len(b)), k=len(b))) for b in blocks]
            rows = []
            for i in range(rng.randrange(2, 10)):
                q = []
                for keys in groups:
                    setting = dict(zip(sorted(set(keys)),
                                       sorted(rng.sample(range(5), len(set(keys))))))
                    q.extend((setting[z], rng.randrange(5)) for z in keys)
                rows.append(q)
            a, b, samples = verify([5]*len(blocks), blocks, rows)
            count += 1
            total += samples
            top = max(top, a)
    print(count, "mixed families,", total, "rows, largest number of copies", top)


if __name__ == '__main__':
    controls()
