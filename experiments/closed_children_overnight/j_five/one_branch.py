"""Single substitutions fail even along one branch. See order-five-j.tex §37.

No Lean or size search. Direct beta-eta and three-value checks of witnesses,
deletions from the proposed menus, and finite first-occurrence comparisons.
Run with Python 3.9+ and assertions enabled.
"""
from itertools import product

from lags import lifts, valid
from permutations import check_long
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read

F = arrow(*([o]*5))                     # Four arguments, ground result
B6 = arrow(*([o]*7))
BLOCK = [F, S, S, S]
C = arrow(*BLOCK, o)
Y = arrow(C, o)
E0 = arrow(B6, o, o)
E = arrow(E0, o)
R = arrow(*BLOCK, C, o)
GLOBALS = [Y, E, R, o, o]
X = arrow(*GLOBALS, o)
COLOURS = 'UTABCV'
D, H, ID = 0, 1, 2
U_SLOT = (D, ID, ID, ID)
T_SLOT = (2, D, D, D)
V_SLOT = (3, ID, D, D)
V_HIT = (D, H, D, D)


def tracks(n):
    """Round 1 is newest. Increasing n does not reorder old positions."""
    def place(i):
        if i == n-2:
            return i+2
        return min(i+1, n)
    a, d, c, v = [], [], [], []
    for i in range(1, n+1):
        a.extend([(i, 1), (i, 2)])
        d.extend([(i, 1), (i, 3)])
        c.extend([(i, 2), (i, 3)])
        c.extend((j, 1) for j in range(1, n+1) if place(j) == i)
        v.append((i, 1))
    return dict(zip('ABCV', map(tuple, (a, d, c, v))))


def insertions(n):
    prev, now = tracks(n-1), tracks(n)
    ans = {}
    for k, w in now.items():
        assert tuple((i-1, j) for i, j in w if i > 1) == prev[k]
        seen = []
        for i, j in w:
            if i == 1:
                seen.append(j)
            else:
                ans[k, (i-1, j)] = tuple(seen)
        ans[k, None] = tuple(seen)
    return ans


def menu(t, letters=()):
    """First test is quiet. The rest are fresh returns with old source erased."""
    if t == 'U':
        return (U_SLOT,)
    if t == 'T':
        return (T_SLOT,)
    if t == 'V':
        return V_SLOT, V_HIT
    row = [2, D, D, D]
    fresh = []
    for i in letters:
        assert row[i] == D
        v = row.copy()
        v[0], v[i] = 2+i, H
        fresh.append(tuple(v))
        row[i] = ID
    return (tuple(row), *fresh)


def marker(at):
    hits = [(i, j) for i, x in enumerate(at, 1)
            for j, a in enumerate(x) if a == H]
    assert len(hits) <= 1 and all(j > 0 for _, j in hits)
    return hits[0] if hits else None


def next_cut(rows, n):
    rules = insertions(n)
    for t, at in rows:
        demand = rules.get((t, marker(at)), ())
        quiet, *fresh = menu(t, demand)
        yield t, (quiet, *at)
        if fresh:
            old = tuple(tuple(D if a == H else a for a in x) for x in at)
            for row in fresh:
                yield t, (row, *old)


def check_cut(rows, n):
    exact = set()
    active = set()
    words = tracks(n)
    for t, at in rows:
        assert len(at) == n
        s = marker(at)
        if s is None:
            active.add(t)
        if t in 'UT':
            assert all(x == menu(t)[0] for x in at)
            continue
        w = words[t]
        before = set(w if s is None else w[:w.index(s)])
        passed = {(i, j) for i, row in enumerate(at, 1)
                  for j in (1, 2, 3) if row[j] == ID}
        assert before <= passed
        if t == 'V':
            assert all(at[i-1][0] == 3 for i, _ in before)
        if s is not None and before == passed:
            if t != 'V' or s != (1, 1) or all(r[0] == D for r in at):
                exact.add((t, s))
    assert active == set(COLOURS)
    assert exact == {(t, s) for t, w in words.items() for s in w}
    return len(exact)


def pi(i, n=4):
    return lam([o]*n, lambda *z: z[i])


def slots(row, b, p):
    f = lam([o]*4, lambda *xs: b) if row[0] == D else pi(row[0]-2)
    return (f, *([K(b), K(p), I][j] for j in row[1:]))


def supply(t, b):
    dead = lam([o]*4, lambda *xs: b)
    if t in 'UT':
        return lam([C], lambda c: c(*slots(menu(t)[0], b, b)))
    if t == 'V':
        return lam([C], lambda c: c(dead, K(c(pi(1), I, I, I)), I, I))

    def give(c):
        def guard(i):
            return lam([o], lambda z: c(pi(i), *(
                K(z) if j == i else I for j in (1, 2, 3))))
        return c(pi(0), *(guard(i) for i in (1, 2, 3)))
    return lam([C], give)


def values(t, b, g, shifted):
    tag = pi(COLOURS.index(t), 6)
    if t in 'UT':
        result = lam([E0], lambda c: b if shifted else
                     g(lam([o], lambda z: c(tag, z))))
    else:
        result = lam([E0], lambda c: c(tag, b))
    alias = lam(BLOCK+[C], lambda f, x, a, d, c: c(f, x, a, d))
    end = b if shifted or t in 'UT' else g(I)
    return supply(t, b), result, alias, end, b


def terminal(n, plain=False, bad=False):
    words = tracks(n)

    def make(y, e, r, z, b, *locals_):
        def node(i, letters):
            if i < n:
                f, *hs = locals_[4*i:4*i+4]
                ft = lam([o]*4, lambda *vs: f(*vs))
                us = [lam([o], lambda v: h(v)) for h in hs]
                return r(ft, *us, lam(BLOCK, lambda *block:
                         node(i+1, letters+[block])))

            def string(w, end):
                for i0, j in reversed(w):
                    end = letters[i0-1][j](end)
                return end

            def select(d, v):
                u, t, tail = v, v, z
                for f, x, a, h in reversed(letters):
                    u = x(a(h(u)))
                    t = f(t, b, b, b)
                    if plain:
                        tail = x(tail)
                    elif bad:
                        tail = x(f(tail, b, b, b))
                    else:
                        tail = x(f(b, tail, b, b))
                return d(u, t, *(string(words[k], z) for k in 'ABC'), tail)
            return e(lam([B6, o], select))
        return node(0, [])
    term = lam(GLOBALS + BLOCK*n, make)
    assert order(term.ty) == 5
    check_long(term)
    return term


def close(n, term):
    def bind(y, e, r, z, b):
        def step(i, args):
            if i == n:
                return term(y, e, r, z, b, *args)
            return y(lam(BLOCK, lambda *block: step(i+1, block+args)))
        return step(0, ())
    return lam(GLOBALS, bind)


def test_row(term, t, at, omit=0):
    shifted = marker(at) is not None

    def run(b, g, p):
        args = [v for _ in range(omit) for v in (pi(0), I, I, I)]
        args.extend(v for row in at for v in slots(row, b, p))
        return term(*values(t, b, g, shifted), *args)
    return read(run, int(shifted))


def direct():
    from crossing import iterative
    from replay import ROW
    assert [order(t) for t in (C, Y, E, R, X, J.ty)] == [3, 4, 4, 4, 5, 4]
    rows = tuple((t, ()) for t in COLOURS)
    counts = []
    cut_tests = packed = full = 0
    for n in range(6):
        if n:
            rows = tuple(sorted(set(next_cut(rows, n))))
        exact = check_cut(rows, n)
        counts.append((len(rows), exact))
        m = terminal(n)
        if n <= 4:
            for bad in (False, True):
                solution = close(n, terminal(n, bad=bad))
                assert solution.ty == X
                tests = [test_row(solution, t, ()) for t in COLOURS]
                for t, test in zip(COLOURS, tests):
                    expected = not (bad and n > 0 and t == 'V')
                    # The continuation interpreter takes >200,000 steps on C at n=4.
                    assert (normal(test) == normal(ROW)) == iterative(test, 600_000) == expected
                    full += 1
                assert (normal(pack(tests)) == normal(J)) == (not bad or not n)
                packed += 1
        # At each cut check the actual suffix, then drop two newer rounds.
        # Direct instantiation of that suffix loses a V test. Change its V arm
        # and repeat exactly that instantiation. All rows now succeed.
        plain = terminal(n+2, plain=True)
        extra = terminal(n+2)
        for t, at in rows:
            check_row(test_row(m, t, at), True)
            check_row(test_row(plain, t, at, 2), True)
            cut_tests += 2
        for t, at in rows:
            if t == 'V' and marker(at) == (1, 1) and all(r[0] == D for r in at):
                check_row(test_row(extra, t, at, 2), False)
                cut_tests += 1
                break
        else:
            assert n == 0
    print('distinct rows, exact local returns at levels 0..5:', counts)
    print('typed tests:', full, 'initial,', packed, 'packed,', cut_tests, 'at cuts')


def necessary_tests():
    seen = {(t, ()) for t in 'UTV'}
    for n in range(1, 6):
        seen.update((k, v) for (k, a), v in insertions(n).items() if k != 'V')
    checks = 0
    for t, letters in sorted(seen):
        tests = menu(t, letters)
        for inside in range(1+int(t not in 'UT')):
            for i in range(len(tests)):
                def example(b, hit):
                    def body(f, x, a, d):
                        if t in 'UT':
                            return b
                        if t == 'V':
                            return x(b) if i == 0 else f(b, hit, b, b)
                        lost = letters[i-1] if i else 0
                        arms = [b] + [h(b) for h in (x, a, d)]
                        if i:
                            arms[0] = (x, a, d)[lost-1](hit)
                            arms[lost] = b
                        return f(*arms)
                    return lam(BLOCK, body)

                # The actual application fails. Every remaining test passes.
                def trial(b, g, p):
                    return supply(t, b)(example(b, p if inside else g(I)))
                check_row(read(trial, inside), False)
                checks += 1
                for j, at in enumerate(tests):
                    def probe(b, g, p):
                        hit = p if inside else b if j else g(I)
                        return example(b, hit)(*slots(at, b, p))
                    check_row(read(probe, int(inside or j > 0)), j != i)
                    checks += 1
    print('menu deletion checks:', len(seen), 'labelled menus,', checks, 'normalizations')


def comparisons():
    def ws(n):
        ts = tracks(n)
        return tuple(ts[t] for t in 'ABC') + (((1, 1),),)
    cases = remove = 0
    for n, m in product(range(3, 13), repeat=2):
        src, dst = ws(n), ws(m)
        assert lifts(src, dst) == (m == n), (m, n)
        if m > n:
            shift = m-n
            sub = {(i, j): () if i <= shift else ((i-shift, j),)
                   for i in range(1, m+1) for j in range(1, 4)}
            assert valid(src[:3], dst[:3], sub) and not valid(src, dst, sub)
            remove += 1
        cases += 1
    assert lifts(ws(2), ws(3))    # No double delay yet
    print('word tests:', cases, 'ordered pairs,', remove, 'controls without first-position test')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    necessary_tests()
    direct()
    comparisons()
