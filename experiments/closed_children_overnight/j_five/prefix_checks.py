"""Compare the §23.3 prefix test with typed normalization. Python 3.9+.

These finite checks do not call the word decision or a Lean checker.
"""
from itertools import combinations, permutations, product
from math import factorial

from bounded_returns import G, I, P, S, arrow, b, g, lam, normal, o, snd
from lists_prepare import check, replace
from prefix_orders import H, L, M, PASS, chain, isolated, select, solve, supply
from uniform import const, prefix


def words(alphabet):
    for k in range(len(alphabet)+1):
        yield from permutations(alphabet, k)


def steps(q, path, r):
    """Run just block r. Record absolute positions even on backwards jumps."""
    positions = []
    while True:
        for i, (block, j) in enumerate(path):
            if block == r and q[j] != L:
                positions.append(i)
                x = q[j]
                if x in (H, M):
                    return x, positions
                q = x
                break
        else:
            return PASS, positions


def threshold(q, path, d):
    terminal = []
    for r in range(d):
        x, positions = steps(q, path, r)
        if x != PASS:
            terminal.append((max(positions), x))
    return min(terminal)[1] if terminal else PASS


def reset(q, path, d):
    """Restart a block and reset all later binders. Keep earlier states."""
    states = [q]*d
    for _ in range(10000):
        for r, j in path:
            x = states[r][j]
            if x == L:
                continue
            if x in (H, M):
                return x
            states[r:] = [x] + [q]*(d-r-1)
            break
        else:
            return PASS
    raise RuntimeError('control trace too long')


def scan(q, path, d):
    seq = [()]*d
    for r, j in path:
        seq[r] += (j,)
        x = isolated(q, seq[r])
        if x != PASS:
            return x
    return PASS


def typed(t, y):
    # Only in this check, use a fresh endpoint for the spare in T. A pass
    # must return it. A terminal miss still has to return the supplier's b.
    nf = normal(lam([o, G, o], lambda z, h, v:
                    t(replace(y, {b: z, g: h}), v)))[1]
    return {(2, ()): PASS, (0, ()): M, (1, ((3, ()),)): H}[nf]


def compare(q, t, y, path, d):
    x = typed(t, y)
    assert reset(q, path, d) == threshold(q, path, d) == scan(q, path, d) == x
    return x


def boundary(d, rows, supports):
    """Check inclusion-maximal successes and minimal failures at this d."""
    maxima = {s for s in supports if not any(s < t for t in supports)}
    blockers = {frozenset()}
    for s in maxima:
        candidates = {v | {i} for v in blockers for i in set(rows)-s}
        blockers = {v for v in candidates if not any(w < v for w in candidates)}
    for s in maxima | blockers:
        qs = [rows[i] for i in sorted(s)]
        result = solve(2, qs)
        assert (result is not None and result[0] <= d) == (s in maxima)
        if result is not None:
            k, path = result
            t = chain(2, k, path)
            for q in qs:
                check(t(supply(q), b), 0, True)
    # Inclusion and exclusion on the downward closures, no list enumeration.
    count = sum((-1)**(k+1) * (1 << len(frozenset.intersection(*part)))
                for k in range(1, len(maxima)+1) for part in combinations(maxima, k))
    summary = len(maxima), len(blockers), count
    assert summary == [(1, 25, 1), (2, 45, 2032), (6, 18, 13312)][d]
    print('blocks', d, 'maxima, minimal failures, accepted sets', summary)


def two_slots():
    # At most one restart on each isolated run. This realizes all possible
    # response tables on two slots, but not every syntax realizing a table.
    fields = (L, H, M, *product((L, H, M), repeat=2))
    queries = tuple(words(range(2)))
    pool = {}
    for q in product(fields, repeat=2):
        key = tuple(isolated(q, w) for w in queries)
        pool[q] = supply(q), key
    rows = {key: q for q, (_, key) in pool.items()}
    assert (len(pool), len(rows)) == (144, 25)
    n = 0
    for d in range(3):
        supports = set()
        for path in words(tuple(product(range(d), range(2)))):
            t = chain(2, d, path)
            answers = {}
            for q, (y, key) in pool.items():
                x = compare(q, t, y, path, d)
                assert answers.setdefault(key, x) == x
                n += 1
            supports.add(frozenset(i for i, x in answers.items() if x == H))
        boundary(d, rows, supports)
    assert n == 144*(1+5+65)
    print('two slots, typed path tests', n)


def interleave():
    # Slots 1,2 of the first block and 1,2 of the second.
    a, u, c = (H, M), ((L, M), H), select((0, 1))
    rows = (a, u, c)
    cross = ((0, 0), (1, 1), (0, 1))
    assert solve(2, rows) == (2, cross)
    for q in rows:
        check(chain(2, 2, cross)(supply(q), b), 0, True)
    # Allow partial orders in a serial solution.
    choices = tuple(words(range(2)))
    for d in (1, 2, 3):
        ok = any(all(typed(t, supply(q)) == H for q in rows)
                 for seq in product(choices, repeat=d)
                 for t in [chain(2, d, tuple((r, j) for r, w in enumerate(seq)
                                             for j in w))])
        assert ok == (d == 3)

    # A hit jumps back from position 3 to 1. The competing miss at 2 wins.
    q = L, (H, M)
    assert steps(q, cross, 0) == (H, [2, 0])
    assert steps(q, cross, 1) == (M, [1, 1])
    assert compare(q, chain(2, 2, cross), supply(q), cross, 2) == M
    ordered = ((0, 0), (0, 1), (1, 1))
    assert compare(q, chain(2, 2, ordered), supply(q), ordered, 2) == H
    # A fixed left path can fail if right projections are allowed.
    t = prefix(2, 1, lambda fs, z: fs[0][0](z, fs[0][1](z, z)))
    y = lam([arrow(P, P, o)], lambda h: h(snd, const(g(I))))
    check(t(y, b), 0, True)
    check(chain(2, 1, ((0, 0),))(y, b), 0, False)
    # Two individual hits need not combine.
    assert solve(2, ((H, M),)) and solve(2, ((M, H),))
    assert solve(2, ((H, M), (M, H))) is None
    print('interleaved 2, serial 3, backwards jump and limits passed')


def at_full(m, targets):
    """Pass on all proper prefixes. Assign chosen terminal outcomes."""
    def go(v):
        if len(v) == m:
            return targets.get(v, (L,)*m)
        return tuple(L if j in v else go(v+(j,)) for j in range(m))
    return go(())


def cycles():
    tested = 0
    for m in (1, 2, 3):
        perms = tuple(permutations(range(m)))
        n = factorial(m)
        qs = tuple(map(select, perms))
        for i, q in enumerate(qs):
            for v in words(range(m)):
                assert isolated(q, v) == (H if v == perms[i] else PASS)
                assert typed(chain(m, 1, tuple((0, j) for j in v)),
                             supply(q)) == isolated(q, v)
        # Each requested order needs a different block, even after duplication.
        for k in range(n+1):
            for rows in combinations(qs, k):
                d, path = solve(m, rows+rows)
                assert d == k
                t = chain(m, d, path)
                for q in rows:
                    check(t(supply(q), b), 0, True)
                tested += 1

        # All proper sublists of this cycle succeed.
        cycle = tuple(at_full(m, {pi: H, perms[(i+1) % n]: M})
                      for i, pi in enumerate(perms)) if n > 1 else ((M,),)
        assert solve(m, cycle) is None
        for i in range(n):
            rows = cycle[:i] + cycle[i+1:]
            d, path = solve(m, rows)
            assert d == n-1
            for q in rows:
                check(chain(m, d, path)(supply(q), b), 0, True)
        print('arity', m, 'least blocks and minimal rejection size', n)
    assert tested == 70
    print('all subsets of the selector examples with duplicates', tested)


def markers():
    # Mark the result of each syntactic callback re-entry with a fresh a.
    for m in (1, 2, 3):
        perms = tuple(permutations(range(m)))
        d = len(perms)
        target = perms[-1]
        q = select(target)
        counts = []
        for reverse in (False, True):
            path = tuple((d-1-r if reverse else r, j)
                         for r, pi in enumerate(perms) for j in pi)
            t = chain(m, d, path)
            for pi in perms:
                check(t(supply(select(pi)), b), 0, True)

            # The endpoint should be distinct from the hit.
            def run(a, h, z):
                return t(replace(supply(q, a), {g: h, b: z}), z)
            nf = normal(lam([S, G, o], run))[1]
            n = 0
            while nf[0] == 0:
                nf, = nf[1]
                n += 1
            assert nf == (1, ((3, ()),))
            expected = 0
            for pi in perms:
                k = next((i+1 for i, (u, v) in enumerate(zip(pi, target))
                          if u != v), m-1)
                expected = expected + k + (k*expected if reverse else 0)
            assert n == expected
            counts.append(n)
        assert counts == {1: [0, 0], 2: [2, 3], 3: [8, 143]}[m]
        print('arity', m, 'markers in binder order and reverse', counts)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    two_slots()
    interleave()
    cycles()
    markers()
