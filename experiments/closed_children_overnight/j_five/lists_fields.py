"""Theorem 23.1. A family with a direct order-five test in both directions.

For Y = F(x1,...,xn) and z = b, normalize ANY answer on fresh ground
x1,...,xn,b. Its long form is one of these variables. The same applies
after packing the two inputs. Thus an answer exists exactly when one
coordinate hits in every row (n >= 1). This proof supplies the negative
cases independently of any cutoff or procedure on words.
"""
from collections import Counter
from itertools import product

from bounded_returns import I, K, P, arrow, b, g, lam, normal, o, order, p, validate
from lists_prepare import check, closure, lower, replace, row
from replay import ROW
from rows import left, right
from uniform import const, pull, recover, supply, types


def callback(k):
    return arrow(*([P]*k), o)


def fields(xs):
    return lam([callback(1+len(xs))],
               lambda c: c(left, *(const(x) for x in xs)))


def formula(xs, z):
    """The packed argument calculated by hand for the last input z=b."""
    return lam([callback(2+len(xs))], lambda c:
               c(left, const(c(right, left, *(const(x) for x in xs))),
                 *([const(z)]*len(xs))))


def test(j, n, z):
    return lam([P]*(n+2), lambda d, x, *r: d(x(z, z), r[j](z, z)))


def packed_answers(u, n, j):
    def nested(X, z):
        def apply(d, x, *r):
            repeat = X(lam([P]*(n+2), lambda *_: x(z, z)))
            # Padding by a constant callback and reusing the same X.
            return d(repeat, r[j](repeat, z))
        return X(lam([P]*(n+2), apply))

    def other(X, z):
        # Ignore the protocol, including its mode and the first field.
        return X(lam([P]*(n+2), lambda d, x, *r: r[j](x(z, z), z)))

    return (lam([u, o], lambda X, z: X(test(j, n, z))),
            lam([u, o], nested), lam([u, o], other))


def unpack(W, ts):
    # z is an original leading parameter. Use z for every occurrence of
    # the spare in the reconstructed candidate, including the padding.
    return lam(ts, lambda Y, z: W(supply(ts, (Y, z), z), z))


def symbol(n, build):
    """Index of the actual free ground variable selected, n denotes b."""
    t = lam([o]*(n+1), lambda *v: build(v[:n], v[n]))
    validate(t, set())
    _, (i, args) = normal(t)
    assert not args and 0 <= i <= n
    return i


def menu(n, j, stats):
    # These two child tests are jointly sufficient even when the callback
    # occurs inside its own argument. Check them separately and combined.
    def probes(q):
        D, H = const(b), const(q)
        return ((left, H, *([D]*n)),
                (right, left, *(H if i == j else D for i in range(n))))
    for k in range(n):
        C = test(k, n, b)
        outer, inner = probes(p)
        check(C(*outer), 1, True)
        check(C(*inner), 1, j == k)
        e_ty = arrow(o, o, o)
        # Abstract b on both sides only to close the check of a *given*
        # callback. It denotes a fixed spare throughout.
        def lhs(z, q, e):
            t = test(k, n, z)
            u, v = probes(q)
            return replace(e(t(*u), t(*v)), {b: z})
        yes = lam([o, o, e_ty], lambda z, q, e: e(q, q))
        assert (normal(lam([o, o, e_ty], lhs)) == normal(yes)) == (j == k)
        stats["joint_menus"] += 1


def profile_sets(n, actual, stats):
    # A profile is the set of ground fields that hit on a row, on either
    # level. For these inputs repetitions and the order of rows do not
    # affect feasibility. Check all subsets of profiles for n <= 3.
    profiles = range(1 << n)
    assert set(actual) == set(profiles)
    for mask in range(1 << len(profiles)):
        wants = [r for r in profiles if mask >> r & 1]
        possible = (1 << n)-1
        for r in wants:
            possible &= r
        ok = any(all(actual[r][i] for r in wants) for i in range(n))
        assert bool(possible) == ok
        stats["profile_sets"] += 1
        stats["positive_sets"] += ok


def family(n, stats):
    ts = (arrow(callback(n+1), o), o)
    m, c, u = types(ts)
    assert m == n+2 and c == callback(n+2)
    A = arrow(*ts, o)
    assert tuple(map(order, (P, c, ts[0], A, u, arrow(u, o)))) == (2, 3, 4, 5, 4, 5)
    assert closure(A) and not closure(arrow(u, o)) and not closure(arrow(ts[0], o))
    # Check the exact packed formula on fresh variables, before any row
    # substitution. Decoding arbitrary binary slots here is eta expansion.
    explicit = lam([o]*(n+1), lambda *v: formula(v[:n], v[n]))
    generated = lam([o]*(n+1), lambda *v: supply(ts, (fields(v[:n]), v[n]), v[n]))
    assert normal(explicit) == normal(generated)
    answers = []
    for j in range(n):
        menu(n, j, stats)
        original = lam(ts, lambda Y, z: Y(lam([P]*(n+1),
                          lambda d, *r: r[j](z, z))))
        assert symbol(n, lambda xs, z: original(fields(xs), z)) == j
        recovered = lam([u, o], lambda X, z:
                        original(*(recover(X, i, ty, z) for i, ty in enumerate(ts))))
        prefix, d = pull(m, recovered)
        assert d > 0
        trials = (recovered, prefix) + packed_answers(u, n, j)
        for i, W in enumerate(trials):
            back = unpack(W, ts)
            assert back.ty == A
            validate(back, set())
            selected = symbol(n, lambda xs, z: W(formula(xs, z), z))
            assert selected == symbol(n, lambda xs, z: back(fields(xs), z))
            assert selected == (n if i == 4 else j)
            answers.append((W, back, selected))
            stats["symbolic_terms"] += 1

    # Before, g (K b) is a miss. Inside, g I and g (K p) both miss.
    actual = {}
    for w, choices in enumerate(((b, g(I), g(K(b))), (b, p, g(I), g(K(p))))):
        for indices in product(range(len(choices)), repeat=n):
            xs = tuple(choices[i] for i in indices)
            mask = sum(1 << j for j, x in enumerate(indices) if x == 1)
            Y = fields(xs)
            converted = lower(Y) if w else Y
            packed = supply(ts, (converted, b), b)
            for W, back, i in answers:
                ok = bool(mask >> i & 1)
                check(W(packed, b), 0, ok)
                check(back(converted, b), 0, ok)
                check(back(Y, b), w, ok)
                stats["triples"] += 1
            # Record the observed bits for the n one-call callbacks.
            bits = tuple(normal(row(packed(test(j, n, b)), 0)) == normal(ROW)
                         for j in range(n))
            assert actual.setdefault(mask, bits) == bits
            assert bits == tuple(x == 1 for x in indices)
            stats["rows"] += 1
    profile_sets(n, actual, stats)


def mixed_pair():
    # Each singleton succeeds, yet their conjunction has no coordinate.
    first = fields((g(I), b))
    second = fields((g(I), p))
    positive = fields((p, b))
    wrong = replace(second, {p: g(I)})  # skip erasure of the old g
    # Without the extra z the same singleton has a spare answer but no
    # pure answer. Here both the original and packed types have order five.
    alone = arrow(first.ty, o)
    assert order(alone) == 5 and not closure(alone)
    witness = lam([first.ty], lambda Y:
                  Y(lam([P]*3, lambda d, r, s: r(b, b))))
    validate(witness, {b})
    check(witness(first), 0, True)
    check(witness(positive), 1, True)
    check(witness(second), 1, False)

    ts = first.ty, o

    def passing(y):
        packed = supply(ts, (y, b), b)
        return {j for j in range(2)
                if normal(row(packed(test(j, 2, b)), 0)) == normal(ROW)}
    assert passing(first) == {0} and passing(lower(second)) == {1}
    assert not passing(first) & passing(lower(second))
    assert passing(first) & passing(wrong) == {0}
    assert passing(first) & passing(lower(positive)) == {0}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run with assertions")
    totals = Counter()
    mixed_pair()
    for n in (1, 2, 3):
        family(n, totals)
    print(dict(sorted(totals.items())))
