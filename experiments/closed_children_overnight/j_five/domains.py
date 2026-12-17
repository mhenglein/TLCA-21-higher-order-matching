"""Checks for domains.md. Standard library and local scripts, Python 3.9+."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from individual import BIND, REST, TYPES, answer
from merge import m
from ray import branch, mask, path_tests, profiles, ray, value
from replay import I, K, S, arrow, lam, normal, o, order
from rows import C, PAIRS, P, at, left, read, right
from siblings import D, H, L, R, TREES, WIDTHS, forces, table
from support import check_row


def data(i, b, g, p):
    miss, z = K(K(b)), K(b)

    def w(c):
        return (c(left, I, I), c(miss, z, K(c(right, z, I))),
                c(miss, K(c(left, I, z)), z), c(right, z, z))[i]

    def y(c, d):
        swap = lam([o, o], lambda l, r: d(r, l))
        return (c(d, I), c(miss, K(c(d, I))), c(swap, z), c(left, z))[i]

    def e(x, s, v, f, u):
        return (g(lam([o], lambda a: f(s(v(u(a))), b))),
                v(u(g(lam([o], lambda a: f(b, a))))),
                s(f(b, p)), x(b, f(p, b)))[i]

    return (lam([arrow(*BIND, o)], w), lam([C, P], y),
            lam(BIND + REST, e), b)


def term(saved):
    def body(w, y, e, b):
        if not saved:
            return w(lam(BIND, lambda x, s, v:
                         y(lam(REST, lambda f, u: e(x, s, v, f, u)), x)))
        hit = answer(y, e)

        def binary(X, x):
            def both(l, r):
                val = X(x(l, hit), x(hit, r))
                return x(val, val)
            return lam([o, o], both)

        def first(X, S0, V):
            def fresh(x, s, v):
                old = binary(X, x)
                # The separate record here uses the same saved block.
                single = lam([o], lambda z: s(S0(S0(S0(z)))))
                other = lam([o], lambda z: v(V(z)))

                def second(F, U):
                    def again(f, u):
                        return e(old, single, other, binary(F, f),
                                 lam([o], lambda z: u(U(z))))
                    return y(lam(REST, again), old)
                return y(lam(REST, second), X)
            return w(lam(BIND, fresh))
        return w(lam(BIND, first))
    return lam(TYPES, body)


def examples():
    assert [order(x) for x in TYPES] == [4, 4, 3, 1]
    for saved in (False, True):
        witness = term(saved)
        assert order(witness.ty) == 5
        for i in range(4):
            check_row(read(lambda *args: witness(*data(i, *args)), int(i >= 2)), True)
    for i in (2, 3):
        check_row(read(lambda b, g, p: answer(*data(i, b, g, p)[1:3]), 1), True)
    # No new identity can be demanded at s on B. The quiet tuple
    # with an added I passes the control, but w there loses x.
    def wrong(b, g, p):
        w, _, _, _ = data(1, b, g, p)
        return w(lam(BIND, lambda x, s, v: v(g(lam([o], lambda z: x(b, s(z)))))))
    check_row(read(wrong, 0), False)
    for i, output in enumerate((1, 2, 2, 1)):
        # The inner y label supplies L,R,R,L where active. At T,
        # for a stopped parent label the early probe misses instead.
        def probe(b, l, r):
            _, y, _, _ = data(i, b, lam([S], lambda z: b), b)
            d = [left, right, left, K(K(b))][i]
            return y(lam(REST, lambda f, u: u(f(l, r)) if i == 1 else f(l, r)), d)
        assert normal(lam([o]*3, probe)) == normal(
            lam([o]*3, lambda *xs: xs[output]))
    def off(b, l, r):
        _, y, _, _ = data(2, b, lam([S], lambda z: b), b)
        return y(lam(REST, lambda f, u: f(l, r)), K(K(b)))
    assert normal(lam([o]*3, off)) == normal(lam([o]*3, lambda b, l, r: b))
    print("8 conversions, 2 inside answers, 1 quiet failure, 5 path probes")


@lru_cache(None)
def thin(path, n):
    # Minimal positives of B_path(p), not T_path(p).
    v = [D]*n
    out = []
    for k, j in path:
        v[k] = H
        out.append(tuple(v))
        v[k] = j
    return tuple(out+[tuple(v)])


def apply_one(h, i, F, controllers, places, sizes, extra=None):
    val = h
    if sizes[i] == 1 and i in places:
        for row in controllers:
            val = m(val, row[i])
    val = m(val, F[i])
    if val >= L and i == extra and val == R+1:
        return H
    return val


def blocks():
    counts = Counter()
    for y in profiles(True):
        good = table(y)
        for c in TREES:
            if not y(mask(c, PAIRS)):
                continue
            counts["pairs"] += 1
            path, last, beta = ray([c], y, WIDTHS, PAIRS)
            path = tuple(path)
            assert forces(sum(at(*b) for b in beta)) <= good
            v = thin(path, 2)
            assert y(mask(branch(path, H, WIDTHS, D), PAIRS))
            assert forces(sum(at(*a) for a in v)) <= good
            context = {1} if path and path[0][0] == 1 else set()
            for F, B, C0, h in product(v, v, v, beta):
                z = tuple(apply_one(h[i], i, F, [B, C0], context, WIDTHS)
                          for i in range(2))
                assert value(c, z)
                counts["checks"] += 1
                if context and 0 in dict(path) and z[0] >= L and z[1] >= L:
                    assert B[1] == C0[1] == L
                    counts["domain"] += 1
    assert counts == dict(pairs=1152, checks=29408, domain=256)
    print("independent retained tests", dict(counts))


def monitor(paths, quiet, unary):
    need = set()
    for path in paths:
        for k, i in enumerate(path):
            if i not in unary:
                need.update(j for j in path[:k] if j in unary and j not in quiet)
    while True:
        older = {j for path in paths for k, i in enumerate(path) if i in need
                 for j in path[:k]}
        if not older <= unary:
            return None
        if older <= need:
            return frozenset(need)
        need |= older


def crossing():
    # A path placing u before f and another placing it after f.
    # A controller's stop at f can make its later u a miss.
    assert monitor([(1, 0), (0, 1)], set(), {1}) is None
    assert monitor([(1, 0), (0, 1)], {1}, {1}) == frozenset()
    # A transitive obstruction involving the order of two full letters.
    assert monitor([(3, 1, 0), (2, 3), (0, 2)], {2, 3}, {1, 2, 3}) is None
    def raw(b, g, p, monitor_u, stop):
        # t2: the earlier stop F1=(H,D) left u1 at D. The new call
        # passes f2,u2 before consulting f1, which would hit.
        y = lam([C, P], lambda c, d: c(d, I))
        e = lam([P, S, P, S], lambda f, u, h, v: h(v(f(u(p), b)), b))
        def at_first(f1, u1):
            def next_call(h, v):
                w = lam([o], lambda z: v(u1(z))) if monitor_u else v
                return e(f1, u1, h, w)
            return y(lam(REST, next_call), left)
        c1 = lam(REST, at_first)
        # Both placements succeed on the original supply.
        return c1(K(K(p)), K(b)) if stop else y(c1, left)
    for flag, stop in product([False, True], repeat=2):
        check_row(read(lambda *xs: raw(*xs, flag, stop), 1), not (flag and stop))
    F, fresh, old = (L, L), (L, L), (H, D)
    for keep, expected in [({1}, D), (set(), H)]:
        # Fresh and joint controller pass. Adding the separate u loses p.
        z = [apply_one(fresh[i], i, F, [old], keep, WIDTHS) for i in range(2)]
        assert value((0, ((1, (H,)), D)), z) == expected
    print("4 typed crossing controls, 3 monitor tests")


def orders():
    n = 4
    sizes = (1, 1, 2, 3)
    paths = [s for k in range(n+1) for s in permutations(range(n), k)]
    checks = Counter()
    for p, q in product(paths, repeat=2):
        for full in (set(), {0}, {1}, {0, 1}):
            chosen = monitor([p, q], full, {0, 1})
            checks["orders"] += 1
            valid = []
            for v in (set(), {0}, {1}, {0, 1}):
                if all(all(i in full or i in v or i >= 2 or
                           not any(j >= 2 for j in path[k+1:])
                           for k, i in enumerate(path)) and
                       all(i not in v or set(path[:k]) <= v for k, i in enumerate(path))
                       for path in (p, q)):
                    valid.append(v)
            if chosen is None:
                assert not valid
                checks["blocked"] += 1
            else:
                assert chosen in valid and all(chosen <= v for v in valid)
    # A saved tuple for a separate record can have just the unaries,
    # even when the joint block is available through the whole path.
    for p in paths:
        front = p[:next((k for k, i in enumerate(p) if i >= 2), len(p))]
        for j in product(*(range(L, L+sizes[i]) for i in p)):
            path = tuple(zip(p, j))
            for l in range(len(front)+1):
                v = set(front[:l])
                for F, earlier, fresh in product(thin(path, n),
                                                 thin(path[:len(front)], n),
                                                 path_tests(path, None, sizes)):
                    z = [apply_one(fresh[i], i, F, [earlier], v, sizes, 3)
                         for i in range(n)]
                    for k, (i, a) in enumerate(path):
                        if z[i] == H:
                            break
                        assert z[i] == a
                        if i >= 2:
                            assert a in (L, R)
                            assert all(earlier[t] == L for t in v)
                    checks["outside"] += 1
                for C0 in thin(path, n):
                    if any(C0[i] != L for i in v):
                        continue
                    for k, (w, a) in enumerate(path):
                        if w >= 2 and a in (L, R):
                            # All intermediate diagonal blockers are full.
                            out = next((C0[i] for i in p[:k] if i not in v and C0[i] < L),
                                       C0[w])
                            assert out in (a, H)
                            checks["label"] += 1
    assert checks == dict(orders=16900, blocked=6616, outside=27505, label=2692)
    print("orders and labels", dict(checks))

def changed():
    # Keep the first block for t even if another set has changed tags.
    # Its earlier u-stop could be lost with only the new joint block.
    C0, F, h = (D, H), (L, L), (L, L)
    for keep, hit in [(set(), False), ({1}, True)]:
        z = [apply_one(h[i], i, F, [C0], keep, WIDTHS) for i in range(2)]
        assert value((1, ((0, (H, D)),)), z) == H
        assert (z[1] == H) == hit and (C0[0] == D)
        if not hit:
            assert z[1] == z[0] == L

    # The reserved comparison. Each predecessor set is an initial
    # segment of this word. The shorter fresh prefix can also hit.
    stats = Counter()
    for n in range(5):
        w = tuple((i, L) for i in range(n))
        for width, cut in product(range(n+1), repeat=2):
            places = set(range(width))
            for a, c0, c1, b in product(thin(w, n), thin(w, n),
                                        thin(w, n), thin(w[:cut], n)):
                assigned = [apply_one(b[i], i, a, [c0, c1], places, [1]*n)
                            for i in range(cut)]
                result = next((v for v in assigned if v != L), L)
                assert result != D
                if H in b or H in a[:cut]:
                    assert result == H
                stats["prefix"] += 1
    assert stats['prefix'] == 12470
    print("2 changes of joint record", dict(stats))


def generations():
    # One slot and one base record, one set. Compute the closure
    # under inheritance, binary unions and new labels.
    empty = frozenset()
    lists, names = {empty}, set()
    while True:
        before = lists.copy()
        for x, y in product(before, repeat=2):
            z = x | y
            for d in [L, R]:
                if any(a[0] == d for a in z):
                    lists.add(z)
                else:
                    for record in (0,):
                        label = (d, record, z)
                        names.add(label)
                        lists.add(z | {label})
        if lists == before:
            break
    assert all(z <= u for u in lists for d, record, z in u)
    assert all(not v for d, record, z in names for e, k, v in z)
    assert any(z for d, record, z in names)
    assert (len(lists), len(names)) == (9, 4)
    print("closed lists", len(lists), "labels", len(names))


if __name__ == "__main__":
    examples()
    blocks()
    crossing()
    orders()
    changed()
    generations()
