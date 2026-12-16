"""Occurrence choices, moving a subset inside, and pruning. See sites.md."""
from collections import Counter
from itertools import product

from catalogue import BEFORE, INSIDE, catalogue, moves
from replay import G, I, J, K, S, arrow, lam, normal, o, order
from rows import ALL, C, N, P, Y, at, left, mask, read, right, shift, subset
from support import check_row


def cuts(seeds, levels):
    """Pairs (table, table after cutting any ground subtrees to b)."""
    copies = 1 if levels == 1 else 1 + (1 << N)
    a, l, r = (copies * mask(lambda f, v: f == i) for i in (1, 2, 3))
    b, s = (copies * mask(lambda f, v: v == i) for i in (1, 2))
    pairs = set(seeds)
    while True:
        old = list(pairs)
        for x, u in old:
            pairs.add((x, 0))
            pairs.add((b | (s & x), b | (s & u)))
            for y, v in old:
                pairs.add((a | (l & x) | (r & y), a | (l & u) | (r & v)))
        if len(old) == len(pairs):
            return pairs


def pruning():
    inside = cuts([(0, 0), (ALL, ALL)], 1)

    def under(t):
        return mask(lambda f, v: t & at(shift(f), shift(v)))

    before = cuts([(under(t), under(v)) for t, v in inside], 2)
    for pairs, tables in [(inside, INSIDE), (before, BEFORE)]:
        assert all(subset(u, t) for t, u in pairs)
        assert {t for t, _ in pairs} == {u for _, u in pairs} == set(tables)
    directions = Counter()
    checks = Counter()
    for a, _, _ in catalogue():
        win = frozenset(t for t in a if a[t])
        need = set()
        for t, u in before:
            if not a[t]:
                continue
            for (f, h), _ in moves(win, t):
                # Any cut preserving y's result preserves each met quiet test.
                keeps = bool(u & at(f, h))
                assert not a[u] or keeps
                if f in (2, 3) and not t & at(0, h):
                    need.add(f)
                checks[bool(a[u]), keeps] += 1
        directions[tuple(sorted(need))] += 1
    print("pruning pairs", len(inside), len(before),
          "preserves application/quiet", sorted(checks.items()),
          "used directions", sorted(directions.items()))
    assert (len(inside), len(before)) == (105, 187)
    assert checks == {(False, False): 24745, (False, True): 900, (True, True): 14136}
    assert directions == {(): 3, (2,): 38, (3,): 38, (2, 3): 206}


def choices():
    # The two uses of the same f can need different directions.
    e_type = arrow(S, S, o)
    assert [order(t) for t in (e_type, Y, arrow(Y, e_type, o), J.ty)] == [3, 4, 5, 4]
    polar = left, right

    def test(a, separate, policy):
        def run(b, g, p):
            y = lam([C], lambda c: c(polar[a], I))
            e = lam([S, S], lambda v, w: g((v, w)[a] if separate else v))

            def body(f, h):
                def site(k, x, z):
                    if policy is None:
                        return f(x, z)
                    j = policy[k]
                    u = lam([o], lambda r: f(r, b) if j == 0 else f(b, r))
                    return u((x, z)[j])
                t = lam([o], lambda x: site(0, x, b if separate else x))
                u = lam([o], lambda z: site(1, b, z))
                return e(t, u)
            return y(lam([P, S], body))
        return read(run, 0)
    for separate in [True, False]:
        for a in range(2):
            check_row(test(a, separate, None), True)
            for policy in product(range(2), repeat=2):
                check_row(test(a, separate, policy), policy[a if separate else 0] == a)
    # The inside filler A is p on each of the prescribed inside inputs.
    count = 0
    for k, l, r, j in product(range(4), range(2), range(2), range(2)):
        def run(b, g, p):
            f = [K(K(b)), K(K(p)), left, right][k]
            x, z = (p if l else b), (p if r else b)
            return f(x, p) if j == 0 else f(p, z)
        exact = [0, 1, l, r][k]
        new = [0, 1, l if j == 0 else 1, r if j == 1 else 1][k]
        assert new >= exact
        check_row(read(run, 1), bool(new))
        count += 1
    print("before site choices", 20, "inside improvements or equalities", count)


def moving():
    """A site under lambda. It can also be duplicated by the supply."""
    def body(i, mode):
        def run(b, g, p):
            t = g(I)
            f = (left, right, left, left)[i]

            def e(h):
                return [h(h(t)), t, g(h), h(p)][i]

            def original():
                return e(lam([o], lambda x: f(x, b)))
            if mode == 'original':
                return original()
            # With a missed placeholder, the inside pin, or a replay of M.
            z = {'miss': b, 'pin': p, 'plug': original()}[mode]
            return e(K(z))
        return run

    for i in range(4):
        level = int(i == 3)
        check_row(read(body(i, 'original'), level), True)
        check_row(read(body(i, 'miss'), level), i == 1)
        check_row(read(body(i, 'plug'), level), i != 2)
    # The new row is shifted, including every g in the supply.
    for i in [0, 2]:
        check_row(read(lambda b, g, p: body(i, 'pin')(b, lam([S], lambda v: b), p), 1), i == 0)
    print("moving a proper subset under a binder", 14)


if __name__ == "__main__":
    pruning()
    choices()
    moving()
