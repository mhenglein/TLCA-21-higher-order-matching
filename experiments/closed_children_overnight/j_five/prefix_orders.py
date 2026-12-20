"""Exact prefix search in the left-projection fragment of §23.3. Python 3.9+.

A supply is a finite nonempty tuple. An entry is L, H, M, or a tuple
of the same arity calling the same callback again. Block and slot
indices are zero-based. Each pair (block, slot) denotes one binder.
"""
from itertools import combinations, permutations

from bounded_returns import I, P, arrow, b, fst, g, lam, o, validate
from uniform import const, prefix


L, H, M = 'left', 'hit', 'miss'
PASS = 'pass'


def supply(node, mark=None):
    """Print a typed term over b and g. Do not execute its callback."""
    m = len(node)
    assert m > 0

    def emit(c, q):
        assert isinstance(q, tuple) and len(q) == m

        def slot(x):
            if x == L:
                return fst
            if x == H:
                return const(g(I))
            if x == M:
                return const(b)
            rest = emit(c, x)
            return const(rest if mark is None else mark(rest))

        return c(*(slot(x) for x in q))

    t = lam([arrow(*([P]*m), o)], lambda c: emit(c, node))
    validate(t, {b, g} if mark is None else {b, g, mark})
    return t


def chain(m, d, path):
    """Put this path on the left with a spare in every right child."""
    def tree(blocks, spare):
        t = spare
        for r, j in reversed(path):
            t = blocks[r][j](t, spare)
        return t
    return prefix(m, d, tree)


def isolated(q, word):
    """Stop or pass on one block. Use the whole word at each restart."""
    while True:
        x = next((q[j] for j in word if q[j] != L), None)
        if x is None:
            return PASS
        if x in (H, M):
            return x
        q = x


def table(rows, perms):
    """All usable prefixes and the sets of requests they hit or kill."""
    out = {}
    for i, pi in enumerate(perms):
        for end in range(1, len(pi)+1):
            v = pi[:end]
            results = [q[v] for q in rows]
            hit = frozenset(k for k, x in enumerate(results) if x == H)
            if hit:
                miss = frozenset(k for k, x in enumerate(results) if x == M)
                out[i, end] = hit, miss
    return out


def grow(n, perms, tests, blocks):
    """Greedily extend a block. Fail only when no safe step remains."""
    used = [0]*len(blocks)
    path = []
    live = set(range(n))
    while live:
        for r, i in enumerate(blocks):
            pi = perms[i]
            for end in range(used[r]+1, len(pi)+1):
                if (i, end) not in tests:
                    continue
                hit, miss = tests[i, end]
                if hit & live and not miss & live:
                    path.extend((r, j) for j in pi[used[r]:end])
                    live.difference_update(hit)
                    used[r] = end
                    break
            else:
                continue
            break
        else:
            return None
    return tuple(path)


def solve(m, rows):
    """Return a least number of calls and a path, or None for rejection.

    For small examples only. The number of candidate orders is m!.
    """
    assert m >= 1 and all(len(q) == m for q in rows)
    def responses(q):
        return {v: isolated(q, v) for n in range(m+1)
                for v in permutations(range(m), n)}
    return solve_tables(m, [responses(q) for q in rows])


def solve_tables(m, rows):
    """Accept other left-only terms via their stable isolated responses."""
    assert m >= 1
    if not rows:
        return 0, ()
    for q in rows:
        if q[()] != PASS:
            raise ValueError('expected productive supplies')
        for n in range(1, m+1):
            for v in permutations(range(m), n):
                if q[v] not in (PASS, H, M) or q[v[:-1]] not in (PASS, q[v]):
                    raise ValueError('expected stable responses')
    perms = tuple(permutations(range(m)))
    tests = table(rows, perms)
    for d in range(min(len(rows), len(perms))+1):
        for blocks in combinations(range(len(perms)), d):
            path = grow(len(rows), perms, tests, blocks)
            if path is not None:
                return d, path
    return None


def select(pi):
    """One request accepting just the full order pi in isolation."""
    m = len(pi)
    assert sorted(pi) == list(range(m)) and m >= 1
    q = H
    for k in reversed(range(m)):
        q = tuple(L if j in pi[:k] else q if j == pi[k] else (L,)*m
                  for j in range(m))
    return q
