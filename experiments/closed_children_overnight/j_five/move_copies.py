"""Finite word checks for move_copies.md. Python 3.9+, standard library."""
from collections import Counter, defaultdict
from random import Random


# Token (copy id, role, number). Gap tokens are lists with a common
# subdivision on every reader. Each placement p has a left and right
# reserved piece L and R, and a position X consumed at the call itself.
# F is an additional unused piece. M is a mark.
def trial(r, stats):
    roots, n, steps, copies = 4, 4, 9, 3
    distinguish = {0, 1}
    sites = [[] for _ in range(roots + 2*steps)]
    selections, owner, slot = [], {}, {}
    for i in range(steps):
        use = []
        for _ in range(r.randrange(1, 6)):
            p = len(owner)
            owner[p] = r.randrange(roots + 2*i)
            sites[owner[p]].append(p)
            use.append(p)
            slot[p] = r.randrange(3)
        selections.append(use)
    for line in sites:
        r.shuffle(line)

    def item(c, p):
        return [(c, name, p) for name in 'LXR']

    def gap(c, g):
        return [tok for p in sites[g] for tok in item(c, p)] + [(c, 'F', g)]

    def emitted(c, out):
        return [tok for role, j in out
                for tok in (gap(c, j) if role == 'G' else [(c, 'M', j)])]

    outputs = {}
    original = []
    for t in range(n):
        gs = r.sample(range(roots), r.randrange(2, roots+1))
        w = [tok for g in gs for tok in gap(0, g)]
        for i, use in enumerate(selections):
            first = {}
            for c, name, p in w:
                if name == 'X' and p in use:
                    first.setdefault(slot[p], p)
            out = defaultdict(list)
            if first:
                add = [('G', roots + 2*i + z) for z in range(2)] + [('M', i)]
                r.shuffle(add)
                for entry in add:
                    if r.randrange(6):
                        out[r.choice(list(first.values()))].append(entry)
            outputs[t, i] = out
            for p in use:
                if (0, 'X', p) in w:
                    j = w.index((0, 'X', p))
                    w[j:j+1] = emitted(0, out[p])
        # Some tracks are left intact. A cut can go through a block.
        if t and r.randrange(4):
            w = w[:r.randrange(len(w)+1)]
        original.append(w)

    # Partition the two chosen gaps. All other positions stay fixed.
    def readers(tok):
        return tuple(t for t, w in enumerate(original) if tok in w)

    shifted = set()
    actual = [w.copy() for w in original]
    for g in sorted(distinguish):
        sub = []
        for p in sites[g]:
            left = readers((0, 'L', p))
            right = readers((0, 'R', p))
            assert set(right) <= set(left)
            if left != right:
                sub.append(None)
                stats['set aside'] += 1
                continue
            shifted.add(p)
            if not sub or not sub[-1] or sub[-1][0] != left:
                sub.append((left, []))
            sub[-1][1].append(p)
        for part in sub:
            if not part:
                continue
            ts, ps = part
            curr = [0]*copies
            interleaved = []
            while min(curr) < len(ps):
                j = r.choice([a for a in range(copies) if curr[a] < len(ps)])
                interleaved += item(j+1, ps[curr[j]])
                curr[j] += 1
            stats['moved placements'] += len(ts)*len(ps)
            for t in ts:
                loc = actual[t].index((0, 'L', ps[0]))
                actual[t][loc:loc] = interleaved
        # Use the final old F at its old position. It is outside all
        # interleaved blocks and never carries a trigger in this control.


    for c in range(1, copies+1):
        for i, use in enumerate(selections):
            for t, w in enumerate(actual):
                old = original[t]
                expected = [p for _, name, p in old if name == 'R' and p in use]
                candidates = []
                for j, (a, name, p) in enumerate(w):
                    if p not in use:
                        continue
                    if a == c and name == 'X':
                        candidates.append((j, p, True))
                    if a == 0 and name == 'R' and p not in shifted:
                        candidates.append((j, p, False))
                # Check order even before forgetting repeated indices.
                assert list(dict.fromkeys(p for _, p, _ in candidates)) == expected
                first = {}
                for j, p, fresh in candidates:
                    first.setdefault(slot[p], j)
                stats['first placements'] += len(first)
                if len(first) < len(expected):
                    stats['repeated index'] += 1
                for j, p, fresh in candidates:
                    if owner[p] >= roots:
                        if fresh and (0, 'R', p) in w:
                            stats['new wins' if j < w.index((0, 'R', p))
                                  else 'old wins'] += 1
                        elif not fresh and (c, 'X', p) not in w:
                            stats['old alone'] += 1
                for j, p, fresh in reversed(candidates):
                    block = []
                    if first[slot[p]] == j:
                        block = emitted(c, outputs[t, i][p])
                    w[j:j+int(fresh)] = block
        # Look at this copy and its backups. No other copy may supply
        # an index or new mark for it. A cut can have lost an emission.
        for t, w in enumerate(actual):
            assert not any(a == c and name == 'X' for a, name, p in w)
            now = [(name, p) for a, name, p in w if a in {0, c}]
            wanted = [(name, p) for a, name, p in original[t]]
            assert list(dict.fromkeys(now)) == wanted
            for j, (a, name, birth) in enumerate(w):
                if a != c or name != 'M':
                    continue
                old_rank = original[t].index((0, 'M', birth))
                for payer in range(birth+1, steps):
                    for p in selections[payer]:
                        if (0, 'R', p) not in original[t][:old_rank]:
                            continue
                        # Retain the post-placement witness in the clone.
                        pos = [w.index((0, 'R', p))] if p not in shifted else []
                        if (c, 'R', p) in w:
                            pos.append(w.index((c, 'R', p)))
                        assert pos and min(pos) < j
                        stats['earlier payments'] += 1

    # Several later whole-word uses, with repeated tracks. Check the
    # joint order including all M markers and possible partial cuts.
    for _ in range(4):
        seq = r.choices(range(n), k=r.randrange(1, 8))
        pos = [(name, p) for t in seq for a, name, p in actual[t]]
        old = [(name, p) for t in seq for a, name, p in original[t]]
        ref = list(dict.fromkeys(old))
        assert list(dict.fromkeys(pos)) == ref
        j = r.randrange(len(ref)+1)
        end = len(pos) if j == len(ref) else pos.index(ref[j])
        assert list(dict.fromkeys(pos[:end])) == ref[:j]
        stats['joined cuts'] += 1


if __name__ == '__main__':
    data = Counter()
    rng = Random(210056)
    for _ in range(1000):
        trial(rng, data)
    print(dict(sorted(data.items())))
