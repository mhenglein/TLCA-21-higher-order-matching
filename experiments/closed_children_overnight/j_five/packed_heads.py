"""Finite controls for packed_heads.md. Python 3.9+."""
from collections import Counter
from itertools import product

from choice_words import paired, supplied, supply
from first_child import N, TYPES, Y
from replay import I, S, arrow, lam, normal, o, order
from retry import instance, interface, modified, variants
from rows import P, left, read, right
from support import check_row


def state(early, pref):
    return tuple(i if i != j else -1 for i, j in zip(early, pref))


def policies(stats):
    # unused, on the way to g, first used under g
    use = ((-1, -1), (0, -1), (1, -1), (-1, 0), (-1, 1))
    for matrix in product(product(use, repeat=2), repeat=3):
        all_good = True
        for j in range(2):
            front = {row[j][0] for row in matrix} - {-1}
            below = {row[j][1] for row in matrix} - {-1}
            if len(below) == 2:
                all_good = False
                continue
            choice = min(below or front or {0})
            if len(front | below) > 1:
                states = {state([row[j][0]], [choice]) for row in matrix}
                assert len(states) == 2 and (-1,) in states
                stats["one-slot splits"] += 1
        if not all_good:
            continue
        for bits in product(range(2), repeat=2):
            if any(b >= 0 and b != j for row in matrix for (_, b), j in zip(row, bits)):
                continue
            states = {state([v for v, _ in row], bits) for row in matrix}
            if len(states) != 1:
                stats["separated"] += 1
                continue
            only = next(iter(states))
            new = tuple(i if i >= 0 else j for i, j in zip(only, bits))
            assert all(v in (-1, j) and b in (-1, j)
                       for row in matrix for (v, b), j in zip(row, new))
            stats["common"] += 1
            stats["reset"] += int(new != bits)


def typed(stats):
    # Three projected binary inputs. The callback reads the first two
    # slots before g and the third underneath it. It repeats the first.
    ar = (2, 2, 2)
    ctype = arrow(P, P, P, o)
    for actual in product(range(2), repeat=3):
        y = lam([ctype], lambda c: c(*[(left, right)[q] for q in actual]))
        assert order(y.ty) == 4 and order(arrow(y.ty, o)) == 5
        for pref in product(range(2), repeat=3):
            target = state(actual[:2]+(-1,), pref)

            def term(b, g, _, keep):
                def pick(v, j, x):
                    return v(x, b) if j == 0 else v(b, x)

                def callback(head):
                    def call(f, h, t):
                        def inner(x):
                            return pick(f, actual[0], pick(t, actual[2], x))
                        return pick(f, actual[0], pick(h, actual[1], head(lam([o], inner))))
                    return lam([P]*3, call)
                holes = {s: instance(callback(g if s == keep else lam([S], lambda u: b)),
                                     ar, pref, s) for s in variants(ar, pref)}
                return y(modified(ar, pref, holes))

            for keep in variants(ar, pref):
                ok = keep == target and pref[-1] == actual[-1]
                check_row(read(lambda *v: term(*v, keep), 0), ok)
                stats["designations"] += 1
                stats["two restarts"] += int(ok and -1 not in target[:2])


def controls(stats):
    # These include a nested exit whose first visit differs from
    # the path to g. Erase every hole but the computed one.
    for mode, path in (("exit", (1, -1, -1)), ("via", (0, 0, -1))):
        for pref in ((0, 0, 0), (1, 0, 0)):
            expected = state(path, pref)
            for keep in variants(N, pref):
                def run(b, g, _):
                    y = supply(mode, b)
                    def term(s):
                        use = g if keep == s else lam([S], lambda u: b)
                        return instance(supplied(mode, b, use, (I, I, I)), N, pref, s)
                    return y(modified(N, pref, {s: term(s) for s in variants(N, pref)}))
                check_row(read(run, 0), expected == keep)
                stats["nested"] += 1

    ty = [o, o, S, S, S]
    for mode in (*range(5), "via", "exit"):
        assert order(Y) == 4
        for pref in product(range(2), range(2), [0]):
            def empty(b, z, *old):
                def hole(s):
                    if s == (-1,)*len(N):
                        return lam(interface(N, s), lambda *_: z)
                    c = supplied("via", b, lam([S], lambda _: b), old)
                    return instance(c, N, pref, s)
                return supply(mode, b)(modified(N, pref, {s: hole(s) for s in variants(N, pref)}))

            def twice(b, z, *old):
                c = lam(TYPES, lambda *_: z)
                side = supplied("via", b, lam([S], lambda _: b), old)
                return paired(supply(mode, b), c, side, b, tuple(2+i for i in pref))

            target = normal(lam(ty, lambda b, z, *_: z))
            for body in (empty, twice):
                assert normal(lam(ty, body)) == target
                stats["open probes"] += 1


if __name__ == "__main__":
    counts = Counter()
    policies(counts)
    typed(counts)
    controls(counts)
    print(dict(sorted(counts.items())))
