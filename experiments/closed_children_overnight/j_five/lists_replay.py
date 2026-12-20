"""A mixed list through the paid split of Section 14.4 (Theorem 23.1).

Check the actual calls, including the changed dark traversal, and one
common printed answer. This verifies a supplied example, without deciding
whether arbitrary schedules exist. Python 3.9+ with assertions enabled.
"""
from collections import Counter
from itertools import product

import word_roundtrip as W
from bounded_returns import G, I, K, P, S, b, g, lam, normal, o, order, p, validate
from lists_prepare import check, lower, replace
from uniform import supply


def pinned(i, x):
    # The old g used a bound variable. This input supplies x directly.
    return W.supply(i, lam([S], lambda f: f(x)))


def dark(i, z):
    return W.packed(pinned(i, z), z)


def restart(i, stats):
    """The middle call now contains a further call in its third slot."""
    d = W.DIR[i]

    def explicit(z, n):
        dead = W.k2(z)
        tail = n(dead, d, I)
        q = n(d, W.k2(tail), I)
        return n(W.k2(q), dead, K(q))

    def actual(z, n):
        return W.edited(dark(i, z), z)(n)

    new = normal(lam([o, W.C], actual))
    assert new == normal(lam([o, W.C], explicit))
    old = normal(lam([o, W.C], lambda z, n: W.edited(W.dark(i, z), z)(n)))
    assert old != new
    stats["changed_restarts"] += 1
    for r, s, v in product(range(4), range(4), range(3)):
        def body(z, pin, use_main):
            alphabet = W.k2(z), W.k2(pin), W.L, W.R
            op = W.main(dark(i, z), z) if use_main else W.side(z)
            return op(alphabet[r], alphabet[s], (K(z), K(pin), I)[v])
        assert normal(lam([o, o], lambda z, q: body(z, q, True))) == normal(
            lam([o, o], lambda z, q: body(z, q, False)))
        stats["side_assignments"] += 1


def join(i):
    """Read C L (K2(C R d (K2(C R D d)))) D with one common child."""
    inclusions, words = [], []

    def use(q, slot):
        B, miss = W.reading(i, q)
        V, hit = W.reading(i, q[:slot] + "H" + q[slot+1:])
        assert not miss and hit and set(V) <= set(B)
        inclusions.append((V, B))
        words.extend(B)

    # L takes the second slot, then R takes the third, then stop at b.
    use("DDD", 0)
    use("LDD", 1)
    use("DDD", 0)
    use("RDD", 2)
    use("DDD", 0)
    last, hit = W.reading(i, "RDD")
    assert not hit
    words.extend(last)
    d = "LR"[i]
    menu = "LHD", "R" + d + "H", "RH" + d
    U = set()
    for q in menu:
        test, hit = W.reading(i, q)
        assert hit
        U.update(test)
    assert bool(W.reading(i, menu[-1], damage=True)[1]) == (i == 0)
    assert (W.first(words), U) == (W.SITES, set(W.SITES))

    def actual(z, h, *sites):
        return W.packed(pinned(i, h(I)), z)(lam(
            [P]*3, lambda e, r, s: W.child(i, z, e, r, s, *sites)))

    w, answer = W.peel(normal(lam([o, G]+[S]*4, actual))[1])
    # This time every site is BEFORE the g, and there is none inside.
    # Test the joint support as in Section 13, keeping U for payments.
    assert answer == (1, ((6, ()),))
    assert W.first(w) == W.first(words) and set(w) == set(words) | U
    return W.first(words), U, inclusions


def probe(i, h, outer, test=None):
    """Use the changed erased argument in both enclosing calls."""
    def run(z, obs, final):
        def callback(x, y, u):
            def at(j, t):
                if j == 2:
                    return u(t)
                vs = [z, z]
                vs[h[j]] = t
                return (x, y)[j](*vs)
            v = final if test is None else obs(lam([o], lambda t: at(test, t)))
            for j in reversed(outer):
                v = at(j, v)
            return v
        return W.paired(W.edited(dark(i, z), z), lam(W.TYPES, callback), W.side(z),
                        z, tuple(j+2 for j in h))
    return normal(lam([o, G, o], run))[1]


def payment(stats):
    # The first row stays before. The second comes from an inside input.
    displays = [W.join(0), join(1)]
    assert tuple(len(ds[2]) for ds in displays) == (3, 5)
    for i, (word, U) in enumerate(W.PLAN.check(displays)):
        assert (word, U) == ((2, 0), {2, 0})
        stats["support_inclusions"] += len(displays[i][2])
        h = W.PLAN.directions[i]
        run = W.probes if i == 0 else probe
        for n in range(len(word)+1):
            assert run(i, h, word[:n]) == (2, ())
            stats["outer_passes"] += 1
        for j in U:
            assert run(i, h, word, j) == (1, ((3, ()),))
            assert run(i, h, (), j) != (1, ((3, ()),))
            stats["inner_passes"] += 1
        assert run(i, W.PLAN.directions[1-i], word) == (0, ())


def terms(stats):
    original = ((W.supply(0, g), W.bad(g)), (pinned(1, p), g(I)))
    lowered = (original[0], tuple(map(lower, original[1])))
    assert order(W.X) == 5
    for w, (a, z) in enumerate(lowered):
        def packing(h, v):
            ys = tuple(replace(t, {g: h, b: v}) for t in (a, z))
            return supply((W.U2, o), ys, v)
        def expected(h, v):
            return W.packed(pinned(1, h(I)), v) if w else W.packed(W.supply(0, h), W.bad(h))
        assert normal(lam([G, o], packing)) == normal(lam([G, o], expected))

    for stage, damage in product(("original", "prefix", "edited", "printed"), (False, True)):
        def candidate(a, z):
            Y = W.packed(a, z)
            if stage == "original":
                return W.initial(a, z, damage)
            if stage == "prefix":
                return W.prefix(Y, z, damage)
            if stage == "edited":
                return W.edited(Y, z)(W.main(Y, z, damage))
            return W.paired(W.edited(Y, z), W.PLAN.written(Y, z, damage), W.side(z), z, None)

        term = lam([W.U2, o], candidate)
        assert term.ty == W.X
        validate(term, set())
        if stage == "printed" and not damage:
            assert normal(term) == normal(W.solve_by(W.PLAN))
        for w in (0, 1):
            expected_hit = not (w and damage)
            check(term(*original[w]), w, expected_hit)
            check(term(*lowered[w]), 0, expected_hit)
            stats["row_pairs"] += 1
        # Erasing g even in the before request loses its only source.
        check(term(*map(lower, original[0])), 0, False)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions")
    totals = Counter()
    for index in (0, 1):
        restart(index, totals)
    payment(totals)
    terms(totals)
    print(dict(sorted(totals.items())))
