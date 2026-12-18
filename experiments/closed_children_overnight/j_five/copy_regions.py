"""Finite ordering checks for copy_regions.md. Python 3.9+."""
from collections import Counter, defaultdict
from random import Random


def shuffle(rng, xs):
    seq = list(xs)
    rng.shuffle(seq)
    return seq


def nested(c, e):
    """Make the layout by insertion at the designated gap each time."""
    current = [(0, 'L'), (0, '['), (0, 'M'), (0, ']'), (0, 'R')]
    for i in range(1, e+1):
        if i <= c:
            at = current.index((i-1, '[')) + 1
        else:
            at = current.index((i-1, ']'))
        current[at:at] = [(i, k) for k in ['L', '[', 'M', ']', 'R']]
    current = [(i, z) for i, z in current if z not in '[]']
    left = [(i, 'L') for i in range(c+1)]
    right = [(i, 'R') for i in range(e, c-1, -1)]
    upper = [(i, z) for i in range(c+1, e+1) for z in 'LM']
    lower = [(i, z) for i in range(c-1, -1, -1) for z in 'MR']
    assert current == left + [(c, 'M')] + upper + right + lower
    for i in range(e+1):
        assert [x for a, x in current if a == i] == list('LMR')
    return current


def sample(rng, stats, returning):
    n = rng.randint(3, 7)
    f = rng.randint(2, n-1)
    b = rng.randint(1, 6)
    m = 1 if returning else rng.randint(1, 4)
    gaps = range(m+rng.randint(3, 12))
    middle = ['M'] if returning else ['M'+str(i) for i in range(m)]
    extra = ['A'+str(i) for i in range(rng.randint(1, 4))]
    free = ['L', 'R', *extra]
    regions = free + middle
    orders = {z: shuffle(rng, range(b)) for z in regions}
    # Location of each input gap in the new calculation. Vary both
    # its region and its order within that region independently.
    use = {}
    lists = defaultdict(list)
    sequences = []
    for t in range(n):
        order = shuffle(rng, extra)
        if t < f:
            at = rng.randint(0, len(order))
            order[at:at] = ['L', *shuffle(rng, middle), 'R']
        sequences.append(order)
        for d in shuffle(rng, gaps):
            if t < f and d < m and (returning or not t or rng.randrange(2)):
                z = middle[d]
            else:
                z = rng.choice(extra if t >= f else free)
            use[t, d] = z
            lists[t, z].append(d)

    # Schedule one group per independent region. 'take' is the
    # physical source for an initial copy in that region.
    take = {}
    guard = {}
    block = {}
    later = {}
    if returning:
        centre = b+1
        top = 2*b+2
        base = list(range(top+1))
        guard['L'], guard['R'] = 0, top
        take['L'] = list(range(1, centre))
        take['R'] = list(range(top-1, centre, -1))
        main = nested(centre, top)
        independent = extra
        distant = base[::-1]
    else:
        base = []
        centre = -1
        independent = free
        distant = [centre]
    for i, z in enumerate(independent):
        region = list(range(len(base)+i*(1+b), len(base)+(i+1)*(1+b)))
        guard[z], take[z] = region[0], region[1:]
    suppliers = [x for z in independent for x in [guard[z], *take[z]]]
    for z in independent:
        first = [guard[z], *take[z]]
        block[z] = first + shuffle(rng, set(suppliers)-set(first)) + distant
    for z in middle:
        take[z] = [centre]*b

    for t in range(n):
        seq = sequences[t]
        active = [z for z in seq if z in middle]
        if t < f:
            if returning:
                core = main + [(i, z) for i in suppliers for z in 'LMR']
            else:
                ks = [centre] + shuffle(rng, suppliers)
                core = ([(i, 'L') for i in block['L']] +
                        [(i, z) for i in ks for z in active] +
                        [(i, 'R') for i in block['R']])
        else:
            core = []
        whole = []
        for z in seq:
            if z == 'L':
                whole.extend(core)
            if z in extra:
                whole.extend((i, z) for i in block[z])
        rank = {v: i for i, v in enumerate(whole)}
        assert len(rank) == len(whole)
        for i in suppliers + distant:
            assert [z for j, z in whole if j == i] == seq
        if t < f:
            for z in active:
                k = rank[centre, z]
                assert all(rank[i, z] >= k for i in suppliers+distant)
                assert all(rank[i, 'R'] > k for i in suppliers+distant)
                assert all(rank[i, 'L'] < k for i in take['L']+[guard['L']])
                if returning:
                    stats['late L'] += sum(rank[i, 'L'] > k for i in suppliers+distant)
                else:
                    assert all(rank[i, 'L'] < k for i in suppliers+distant)
        later[t] = rank

    for t in range(n):
        # A spare is before the old suffix in that gap. For the middle
        # use disjoint subdivisions of the centre, not independent sites.
        rank = later[t]
        positions = {}
        expected = []
        images = defaultdict(list)
        expected_final = []
        for z in sequences[t]:
            for j in orders[z]:
                expected.extend((d, j) for d in lists[t, z])
            for d in lists[t, z]:
                pos = lists[t, z].index(d)
                sources = {use[w, d] for w in range(n)}
                # Old gap and mark in each original copy of the suffix.
                expected_final.append(d)
                for i in suppliers+distant:
                    images[d].append((rank[i, z], pos, b))
                for j in range(b):
                    locations = []
                    for u in sources:
                        k = orders[u].index(j)
                        owner = take[u][k]
                        locations.append((rank[owner, z], pos, k, u))
                    first = min(locations)
                    assert first[-1] == z
                    assert first[0] == rank[take[z][orders[z].index(j)], z]
                    stats['other readings'] += len(locations)-1
                    stats['L and R'] += int({'L', 'R'} <= sources)
                    positions[d, j] = first[:-1]
                    # New post-cut marks from this block inherit their
                    # first locations there, even when several readings
                    # of the same gap have different physical suppliers.
                    images[d].append(first[:-1])
                best = min(images[d])
                if z in middle:
                    assert best[0] == rank[centre, z] and best[-1] < b
                else:
                    assert best == (rank[guard[z], z], pos, b)
                stats['guard or centre'] += 1
        assert sorted(positions, key=positions.get) == expected
        assert sorted(images, key=lambda d: min(images[d])) == expected_final
        stats['ordered copies'] += len(expected)
    stats['layouts'] += 1


def controls():
    for n in range(2, 25):
        for j in range(1, n):
            nested(j, n)
    for returning in (False, True):
        rng = Random(210060+int(returning))
        stats = Counter()
        for _ in range(1000):
            sample(rng, stats, returning)
        print("one return" if returning else "one key", dict(stats))


if __name__ == "__main__":
    controls()
