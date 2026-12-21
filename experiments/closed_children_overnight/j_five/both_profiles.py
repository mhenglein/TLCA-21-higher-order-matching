"""Short input representatives, independent enumeration at k=1."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

# 0 is a miss. 1 is a hit at the current level.
# In a ground result j+2 returns the j-th free ground argument.
# A one-slot callback number 2+2l+r tests the slot on the two
# constants l and r. At 6, 7, or 8 it guards and needs L, R,
# or either projection of the slot under that guard.
ALL = range(9)
IN = range(6)
W = (0, 2, 3, 4, 5)
DARK = (0, 2)
shift = (0, 0, 2, 2, 2, 2, 0, 0, 0)


@lru_cache(None)
def inputs(free, dark):
    if dark:
        assert not any(free)
        return tuple((1, v) for v in product(DARK, repeat=len(free)))
    return tuple((i, v) for i in range(2)
                 for v in product(*[(IN if i else ALL) if f else W for f in free]))


@lru_cache(None)
def positions(free, dark):
    return {x: j for j, x in enumerate(inputs(free, dark))}


def reduce_at(code, v, r):
    # First r variables stay free. Bind the last two to the leaves of v.
    assert 2 <= v < 6
    if code == r+2:
        return (v-2)//2
    if code == r+3:
        return v % 2
    assert code < r+2
    return code


def replace(a, j, b):
    return a[:j]+(b,)+a[j+1:]


@lru_cache(None)
def heads(free, r, dark, j):
    raw = inputs(free, dark)
    if not free[j]:
        rest = free[:j]+free[j+1:]
        projection = positions(rest, dark)
        tests = [(projection[i, v[:j]+v[j+1:]], v[j]) for i, v in raw]
        return frozenset(bytes(reduce_at(t[k], a, r) if a else 0 for k, a in tests)
                         for t in values(rest, r+2, dark))
    assert not dark
    restricted = replace(free, j, False)
    position = positions(restricted, dark)

    def evaluate(t, i, v):
        a = v[j]
        if a < 2:
            return a
        if a < 6:
            return reduce_at(t[position[i, v]], a, r)
        assert not i
        q = t[position[1, tuple(shift[x] for x in v)]]
        assert q != 1
        return int(q in (r+2, r+3) and (a == 8 or q-r+4 == a))

    return frozenset(bytes(evaluate(t, i, v) for i, v in raw)
                     for t in values(restricted, r+2, dark))


@lru_cache(None)
def values(free, r, dark=False):
    """Tables of ground terms with r ground variables and one-slot callbacks."""
    raw = inputs(free, dark)
    out = {bytes(len(raw))}
    for j in range(r):
        out.add(bytes([j+2])*len(raw))
    if not dark:
        reduced = (False,)*len(free)
        position = positions(reduced, True)
        tests = [(i, position[1, tuple(shift[x] for x in v)]) for i, v in raw]
        for t in values(reduced, 1, True):
            assert set(t) <= {0, 2}
            out.add(bytes(int(not i and t[k] == 2) for i, k in tests))
    for j in range(len(free)):
        out.update(heads(free, r, dark, j))
    return frozenset(out)


def count_unary():
    free = (True, True)
    all_rows = values(free, 0)
    left = heads(free, 0, False, 0)
    right = heads(free, 0, False, 1)
    assert not left & right
    probes = [positions(free, False)[0, v] for v in product(DARK, repeat=2)]

    def no_source(rows):
        return sum(not any(t[j] for j in probes) for t in rows)

    print("G, G0, R, R0", len(all_rows), no_source(all_rows), len(left), no_source(left))
    print("heads", len(left), len(right), len(all_rows-left-right))
    print("closure sizes", values.cache_info(), heads.cache_info())



def totals():
    free = (True, True)
    all_rows = values(free, 0)
    directions = (heads(free, 0, False, 0), heads(free, 0, False, 1))
    probes = [positions(free, False)[0, v] for v in product(DARK, repeat=2)]

    def solvable(t):
        return any(t[k] for k in probes)

    def fixed(d, other):
        def read(c):
            return int(c == 1 or 2 <= c < 6 and (c-2)//2**(1-other) % 2 or
                       c in (6+other, 8))
        return bytes(read(v[d]) for _, v in inputs(free, False))

    masks = {}
    tallies = Counter()
    for f in product((-1, 0, 1), repeat=2):
        def choices(j):
            if f[j] < 0:
                return all_rows
            if f[1-j] < 0:
                return directions[f[j]]
            return [fixed(f[j], f[1-j])]
        for xy in product(choices(0), choices(1)):
            key = f, xy
            assert key not in masks
            yes = any(map(solvable, xy))
            masks[key] = yes
            tallies[sum(a >= 0 for a in f), yes] += 1
    print('classes and positive singletons', len(masks), sum(masks.values()))
    print(tallies)
    for k in range(3):
        slots = (1, 17, 1)[k]
        dead = (1, 14, 1)[k]
        assert tallies[k, False] == comb(2, k)*2**k*dead**k*29**(2-k)
        assert sum(tallies[k, x] for x in (True, False)) == comb(2, k)*2**k*slots**k*39**(2-k)
    return masks


def compare(masks):
    # First comparison with the older independent normal forms.
    from both_chains import cases, gate, first, NAMES, DIRS, GUARDS
    from both_projection import arms, observe

    samples = [list(arms(w)) for w in range(2)]
    # arms() lists the right-only guard before the left-only guard.
    samples[0][6], samples[0][7] = samples[0][7], samples[0][6]
    old = {}
    for name in NAMES:
        t = gate(name)
        old[name] = bytes(observe(t(samples[i][a], samples[i][c]), i)
                          for i, (a, c) in inputs((True, True), False))
    assert set(old.values()) == values((True, True), 0)
    checked = 0
    for x, y in cases():
        xy = (x.lstrip('*'), y.lstrip('*'))
        f = tuple(DIRS.index(first(z[1:])) if z.startswith('*') else -1
                  for z in (x, y))
        key = f, tuple(old[q] for q in xy)
        assert masks.pop(key) == any(q in GUARDS for q in xy)
        checked += 1
    assert not masks
    print('compared all 117 tests per reading and all', checked, 'productive profiles')


def weighted():
    # N,H,K by finite tables with no word or guard-bit calculation.
    from both_input_three import Tables, e
    checked = 0
    for n, r in product(range(4), (0, 3)):
        flags = (True,)*n
        at = positions(flags, False)
        dark = [at[0, x] for x in product(DARK, repeat=n)]
        present = at[1, (2,)*n]
        roots = [at[1, (2,)*k+(1,)+(0,)*(n-k-1)] for k in range(min(n, 2))]
        weights = (1, 1, 2, 4, 9)
        for allow in (True, False):
            a = Tables(allow)
            rows = {x for x in values(flags, r) if allow or all(x[d] != 1 for d in dark)}
            for j, count in enumerate([a.N, a.H, a.K][:len(roots)+1]):
                if j:
                    rows = {x for x in rows if x[roots[j-1]] == 1}
                assert len(rows) == count(n, r)
                bonus = sum(k-1 for k in weights[2:2+r])
                assert sum(weights[x[present]] for x in rows) == len(rows)+e(n-j)*bonus
                checked += 1
    print('one-slot counts and weighted sums', checked)


if __name__ == '__main__':
    count_unary()
    weighted()
    compare(totals())
