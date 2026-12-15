"""Least local words within a descending table of possible outputs, lags.md."""
from itertools import permutations, product

from one import B, H, T
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, Y, check_row, left, read, right, tables, at


def words(n):
    def delay(i):
        return 2 if i in (1, n-2) else int(i != n)
    a, b, c = [], [], []
    for i in range(1, n+1):
        a += [('x', i), ('a', i)]
        b += [('x', i), ('b', i)]
        c += [('a', i), ('b', i)]
        c += [('x', j) for j in range(1, n+1) if j + delay(j) == i]
    return tuple(tuple(w + [('h', 0)]) for w in (a, b, c))


def valid(old, new, sub):
    for w, v in zip(old, new):
        printed = tuple(dict.fromkeys(x for d in v for x in sub[d]))
        if printed[:len(w)] != w:
            return False
    return True


def lifts(old, new):
    # Allowed pairs shrink. Translate old letters into bits for prerequisite checks.
    alphabet = tuple(sorted(set().union(*old)))
    bits = {x: 1 << i for i, x in enumerate(alphabet)}
    allbits = (1 << len(bits))-1
    positions = {d: [] for d in sorted(set().union(*new))}
    for w, v in zip(old, new):
        assert len(w) == len(set(w)) and len(v) == len(set(v))
        full = sum(bits[x] for x in w)
        req, prev = dict.fromkeys(alphabet, full), 0
        for x in w:
            req[x] = prev
            prev |= bits[x]
        for j, d in enumerate(v):
            positions[d].append((v[:j], req))
    allowed = dict.fromkeys(positions, allbits)
    while True:
        sub, nxt = {}, {}
        for d, places in positions.items():
            # The same x needs the union of as-yet-unmet prerequisites
            # across the tracks where d occurs.
            need = {x: 0 for x in alphabet if allowed[d] & bits[x]}
            for earlier, req in places:
                mask = 0
                for e in earlier:
                    mask |= allowed[e]
                for x in need:
                    need[x] |= req[x] & ~mask
            acc = []
            have = 0
            while True:
                start = have
                for x in need:
                    if not have & bits[x] and not need[x] & ~have:
                        acc.append(x)
                        have |= bits[x]
                if start == have:
                    break
            sub[d], nxt[d] = tuple(acc), have
        if nxt == allowed:
            break
        allowed = nxt
    covers = all(set(w) <= {x for d in v for x in sub[d]}
                 for w, v in zip(old, new))
    assert covers == valid(old, new, sub)
    return covers


def compare():
    ws = [w for i in range(3) for w in permutations((0, 1), i)]
    subs = list(product(ws, repeat=2))
    count = 0
    for family in [list(product(ws, repeat=k)) for k in (2, 3)]:
        for old, new in product(family, repeat=2):
            direct = any(valid(old, new, s) for s in subs)
            assert lifts(old, new) == direct, (old, new)
            count += 1
    print('word comparisons against direct substitutions', count)
    for n, m in product(range(5, 10), repeat=2):
        assert lifts(words(n), words(m)) == (n == m), (n, m)
    print('all 25 ordered comparisons N,M = 5..9 agree with equality')


def moves():
    inside, _ = tables()
    def hit(t, f, v):
        return int(bool(t & at(f, v)))

    def succeeds(t):
        lo, hi = hit(t, B, B), hit(t, B, H)
        return hit(t, T, H if lo else T if hi else B)
    passes_zero = []
    for tests in [((T, B),), ((T, T), (B, H))]:
        assert all(not all(hit(t, *z) for z in tests) or succeeds(t)
                   for t in inside)
        for omitted in tests:
            assert any(not succeeds(t) and all(hit(t, *z)
                       for z in tests if z != omitted) for t in inside)
        passes_zero.append(sum(all(hit(t, *z) for z in tests) for t in inside))
    assert all(not succeeds(t) or hit(t, T, T) for t in inside)
    print('minimal moves and improvement tested on', len(inside),
          'inside tables, moves met on', passes_zero)


def restrict(goals, variables):
    return tuple(tuple(i for i in w if i in variables) for w in goals)


def exact(w, i):
    return frozenset(w[:w.index(i)])


def typed(n, goals, rows):
    yty = arrow(arrow(P, P, o, o), o)
    rty = arrow(S, arrow(S, o), o)
    variables = sorted(set().union(*goals))
    k = len(variables)-7
    assert [order(t) for t in (yty, rty, Y, J.ty)] == [4, 4, 4, 4]

    def body(y, r, u, *args):
        def aliases(j, table):
            if j < len(variables):
                x = variables[j]
                return r(lam([o], lambda z: args[j](z)),
                         lam([S], lambda v: aliases(j+1, {**table, x: v})))

            def apply(seq, z):
                for x in reversed(seq):
                    z = table[x](z)
                return z
            return y(lam([P, P, o], lambda f, g, z:
                         f(g(apply(goals[0], z), apply(goals[1], z)),
                           apply(goals[2], z))))
        return aliases(0, {})

    m = lam([yty, rty, Y]+[S]*len(variables)+[P]*k, body)
    assert order(m.ty) == 5

    def trial(t, x, safe, binary):
        def evaluate(b, g, p):
            def supply(c):
                if t is None:
                    return g(lam([o], lambda z: c(left, left, z)))
                return c(right if t == 2 else left, right if t == 1 else left, b)

            def introduce(c):
                if t is None:
                    return c(left, I)
                return c(left, lam([o], lambda z: c(K(K(b)), K(z))))

            ops = [K(p) if i == x else I if i in safe else K(b) for i in variables]
            fs = [left if j else K(K(b)) for j in binary]
            return m(lam([arrow(P, P, o, o)], supply),
                     lam([S, arrow(S, o)], lambda v, k: k(v)),
                     lam([C], introduce), *ops, *fs)
        return read(evaluate, int(t is not None))

    checks = [trial(None, None, set(variables), (True,)*k)]
    checks.extend(trial(*row) for row in rows)
    for row in checks:
        check_row(row, True)
    for t, w in enumerate(goals):
        check_row(trial(t, None, exact(w, w[-1]), (True,)*k), False)
        assert normal(pack([checks[0], checks[t+1]])) == normal(J)
    return len(checks)+3


def reachable(n):
    goals = words(n)
    current = set().union(*goals)
    choices = [(x, i) for i in range(3, n+1) for x in ('x', 'a', 'b')]
    current.difference_update(choices)
    tracks = restrict(goals, current)
    assert tracks == restrict(words(5), current)
    rows = {(t, x, exact(w, x), ()) for t, w in enumerate(tracks) for x in w}
    assert len(rows) == 17
    for step, name in enumerate(choices):
        current.add(name)
        tracks = restrict(goals, current)
        updated = set()
        for t, x, safe, fs in rows:
            w = tracks[t]
            if name in w[:w.index(x)]:
                updated.add((t, x, safe | {name}, fs+(True,)))
                updated.add((t, name, safe, fs+(False,)))
            else:
                updated.add((t, x, safe, fs+(True,)))
        rows = updated
        for t, name0, safe, fs in rows:
            assert name0 not in safe and exact(tracks[t], name0) <= safe
            assert len(fs) == step+1
        for t, w in enumerate(tracks):
            for x in w:
                assert any(i == t and d == x and safe == exact(w, x)
                           for i, d, safe, _ in rows)
        assert all(any(not fs[j] for *_, fs in rows) for j in range(step+1))
        assert all(any(d != x and x not in safe for _, d, safe, _ in rows)
                   for x in current)
    checks = typed(n, goals, sorted(rows)) if n in (5, 7, 9) else 0
    print('reachable', n, 'calls', len(choices), 'inside rows', len(rows),
          'typed', checks)
    return checks


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    compare()
    moves()
    print('typed total', sum(reachable(n) for n in range(5, 10)), 'products', 9)
