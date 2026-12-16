"""Unary callbacks obtained by fixing a slot on each retry. See retry.md."""
from collections import Counter
from itertools import product

from anchor import projection, transform, under_g
from catalogue import BEFORE, INSIDE, catalogue, moves, print_supply
from replay import I, K, S, arrow, lam, normal, o, order
from rows import C, P, at, callback, left, read, right
from support import check_row


def slot(arity):
    return arrow(*([o]*(arity + 1)))


def variants(arities, chosen):
    """-1 means not yet fixed. No retry fixes the selected index."""
    return tuple(product(*[[-1] + [i for i in range(n) if n >= 2 and i != pick]
                           for n, pick in zip(arities, chosen)]))


def interface(arities, state):
    return [S if n else o for n, j in zip(arities, state) if j < 0]


def instance(c, arities, chosen, state):
    """One actual argument to the added operation. No raw slot is in scope."""
    def body(*xs):
        values = iter(xs)

        def arg(n, j, pick):
            if j >= 0:
                return projection(n, j)
            u = next(values)
            if n < 2:
                return u
            return lam([o]*n, lambda *zs: u(zs[pick]))
        return c(*(arg(n, j, k) for n, j, k in zip(arities, state, chosen)))
    return lam(interface(arities, state), body)


def modified(arities, chosen, holes):
    """Implement the callback passed to y, calling holes at smaller states."""
    def body(*fs):
        def rec(state):
            def arg(i):
                n = arities[i]
                if n < 2:
                    return fs[i]

                def retry(z):
                    def entry(k):
                        if chosen[i] == k:
                            return z
                        return rec(state[:i] + (k,) + state[i+1:])
                    return fs[i](*(entry(k) for k in range(n)))
                return lam([o], retry)
            return holes[state](*(arg(i) for i, j in enumerate(state) if j < 0))
        return rec((-1,)*len(arities))
    return lam([slot(n) for n in arities], body)


def lift(y, args, specs, policy):
    blocks = [variants(ar, ch) for ar, ch in zip(specs, policy)]
    params = []
    actual = []
    for c, ar, ch, states in zip(args, specs, policy, blocks):
        assert len(ch) == len(ar)
        assert all(0 <= sel < max(1, n) for n, sel in zip(ar, ch))
        assert c.ty == arrow(*(slot(n) for n in ar), o)
        for st in states:
            params.append(arrow(*interface(ar, st), o))
            actual.append(instance(c, ar, ch, st))

    def implementation(*names):
        it = iter(names)
        return y(*(modified(ar, ch, {st: next(it) for st in states})
                   for ar, ch, states in zip(specs, policy, blocks)))

    lifted = lam(params, implementation)
    assert order(lifted.ty) <= 4 and order(y.ty) <= 4
    return lifted(*actual)


def mixed():
    labels, seen = Counter(), Counter()
    for a, y, code in catalogue():
        win = frozenset(t for t in a if a[t])
        needs = set()
        for level, (bits, cbs) in enumerate(((a, BEFORE), (y, INSIDE))):
            for t, u in cbs.items():
                if not bits[t]:
                    continue
                need = 0
                if not level:
                    # First used under g exactly when constant hit loses the test.
                    late = {f if not (t & at(1, h)) else 0 for (f, h), _ in moves(win, t)}
                    assert len(late) == 1
                    need = late.pop()
                    if need:
                        assert need in (2, 3)
                        needs.add(need)
                for j in (2, 3):
                    ok = not need or need == j
                    assert ok == bool(bits[transform(j, t, level)])

                    def test(b, g, p):
                        return lift(print_supply(code, b), [callback(u, b, g, p)],
                                    [(2, 1)], [(j-2, 0)])
                    check_row(read(test, level), ok)
                    seen[level, ok] += 1
        required = {j for j in (2, 3) if code[0][0] == j or a[under_g(j, True)]}
        assert needs == required
        labels[tuple(sorted(needs))] += 1
    print('possible directions', sorted(labels.items()), 'tests', sorted(seen.items()))
    assert labels == {(): 119, (2,): 75, (3,): 75, (2, 3): 16}
    return seen


def several():
    """Two successive mismatches, a late test, a second callback and re-entry."""
    cases = Counter()
    specs = [(2, 2, 2, 1, 0), (2, 1)]
    first = arrow(P, P, P, S, o, o)
    for i, j, k, level, source, repeated in product(range(2), repeat=6):
        policy = [(i, j, k, 0, 0), (0, 0)]

        def test(b, g, p, changed):
            def main(f, v, w, h, e):
                def end(x):
                    # A repeated f was already read on the route to g or p.
                    return h(f(b, w(b, x)) if repeated else w(b, x))
                result = end(p) if level else g(lam([o], end))
                return f(e, v(b, result))
            c = lam([P, P, P, S, o], main)
            d = lam([P, S], lambda f, h: f(h(b), b))
            target = p if level else g(I)

            def implementation(u, v):
                def query(z):
                    return u(right, right, right, lam([o], lambda x: v(left, K(x))), z)
                return v(left, K(target if source else query(v(right, K(b)))))
            y = lam([first, C], implementation)
            assert order(y.ty) == 4 and order(arrow(y.ty, o)) == 5
            return lift(y, [c, d], specs, policy) if changed else y(c, d)
        for changed in (False, True):
            desired = bool(not changed or source or level or k == 1)
            check_row(read(lambda *vs: test(*vs, changed), level), desired)
            cases[changed, desired] += 1
    print("multi-callback tests", sorted(cases.items()))
    return cases


def leaves():
    """A sole surviving g can have many syntactically identical x leaves."""
    cases = 0
    for n in (2, 3, 4):
        B = slot(n)

        def bound(rigid, f):
            return rigid(lam([o]*n, lambda *xs: f(*xs)))

        for i in range(n):
            y = lam([arrow(B, o)], lambda c: c(projection(n, i)))
            marked = lam([arrow(B, o)], lambda rigid: y(lam([B], lambda f: bound(rigid, f))))
            expected = lam([arrow(B, o)], lambda rigid: rigid(projection(n, i)))
            assert normal(marked) == normal(expected)
            for j in range(n):
                def test(b, g, p, edited):
                    def contract(d):
                        return g(lam([o], lambda x: d(*(x if not edited or k == j else b
                                                       for k in range(n)))))
                    if edited:
                        return marked(lam([B], contract))
                    c = lam([B], lambda f: contract(lam([o]*n, lambda *xs: f(*xs))))
                    return lift(y, [c], [(n,)], [(j,)])
                for edited in (False, True):
                    check_row(read(lambda *args: test(*args, edited), 0), i == j)
                    cases += 1
    print("single g, repeated leaves", cases)
    return cases


if __name__ == '__main__':
    assert mixed() == {(0, False): 504, (0, True): 7856, (1, True): 5858}
    assert several() == {(False, True): 64, (True, False): 8, (True, True): 56}
    assert leaves() == 58
