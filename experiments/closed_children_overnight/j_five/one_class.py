"""Quiet directions and source extraction for Section 6 of order-five-j.tex.

Small typed suites over the full callback quotients from rows.py.
Use Python 3.9+ and -B. No packages or Lean build.
"""
from collections import Counter, defaultdict
from itertools import product

from branch_sites import D, H, L, R, at, trees
from origins import typed
from replay import I, K, S, arrow, lam, normal, o, order
from rows import C, N, PAIRS, P, Y, at as bit, callback, left, read, right, tables

QUIET = tuple(pair for pair in PAIRS if H not in pair)
ARITIES = (2, 1)


def contexts():
    # Repeating the callback can change the before tests without changing
    # the inside value, including in higher types.
    for i, j in QUIET:
        for variant in ('plain', 'twice', 'relay', 'nested', 'dead'):
            def use(c, b, i=i, j=j, variant=variant):
                a = (K(K(b)), None, left, right)[i]
                u = (K(b), None, I)[j]
                if variant == 'plain':
                    return c(a, u)
                if variant == 'twice':
                    return c(lam([o, o], lambda x, y: c(K(K(a(x, y))), u)), u)
                if variant == 'relay':
                    return c(a, lam([o], lambda z: c(a, K(u(z)))))
                if variant == 'nested':
                    return c(a, K(c(left, u)))
                return c(K(K(c(a, u))), K(b))
            yield use


def directions():
    inside, before = tables()
    groups = defaultdict(list)
    for k in contexts():
        def table(level, t):
            return typed(read(lambda b, g, p: k(callback(t, b, g, p), b), level))
        d = frozenset(t for t, u in inside.items() if table(1, u))
        a = frozenset(t for t, u in before.items() if table(0, u))
        groups[d].append(a)
    counts = Counter()
    counts['contexts'] = sum(map(len, groups.values()))
    counts['inside classes'] = len(groups)
    counts['different before'] = sum(len(set(xs)) > 1 for xs in groups.values())

    # The quiet requirement ranges over *all* terms of equal shift, not
    # just the one which originally worked. The latter shortcut fails.
    def opposite(tests):
        return any(len(set(col) - {D}) > 1 for col in zip(*tests))

    for d, alternatives in groups.items():
        for shift in {t >> N for t in before}:
            original, = [t for t in trees(ARITIES, inside=False)
                         if all((at(t, a) == H) == bool(shift & bit(*a)) for a in PAIRS)]
            possible, too_weak = set(), set()
            for quiet in QUIET:
                hits = {t for t in before if t >> N == shift and t & bit(*quiet)}
                if not hits:
                    continue
                if any(hits & a for a in alternatives):
                    too_weak.add(quiet)
                if not any(hits <= a for a in alternatives):
                    continue
                possible.add(quiet)
                # Put each tested slot around fresh holes at ALL b leaves.
                # Using every b instead of the common leaf also works.
                for index, choice in enumerate(quiet):
                    if choice == D:
                        continue
                    for i in range(ARITIES[index]):
                        def value(f, v):
                            args = f, v
                            branch = original
                            while branch != D:
                                q = args[branch[0]]
                                if q < L:
                                    return q == H
                                branch = branch[q-1]
                            # Only b leaves gain the additional slot application.
                            return args[index] in (H, i + L)
                        probe = sum(bit(f, v) for f, v in PAIRS if value(f, v))
                        assert probe in inside
                        assert (probe in d) == (choice == i + L)
                        counts['pins'] += 1
            if possible:
                assert not opposite(possible)
                counts['coherent'] += 1
            if opposite(too_weak):
                counts['weak conflicts'] += 1
    assert all(counts[n] for n in ('pins', 'coherent', 'different before', 'weak conflicts'))
    return counts


def observer(i, b, g):
    # Two observers with the same constant-miss shift.
    return lam([C], lambda c: g(lam([o], lambda z: c((left, right)[i], K(z)))))


def positive():
    # Z x = y (lambda f v. f (x (v b) b) (v b)).
    # At row 0 the outer K0 tests the left direction under g. K1 at
    # row 1 requires no direction. Its repetition is a negative control.
    def z(y, b, x):
        return y(lam([P, S], lambda f, v: f(x(v(b), b), v(b))))
    ty = arrow(P, o)
    k0 = lam([ty], lambda t: t(left))
    k1 = lam([ty], lambda t: t(lam([o, o], lambda x, y: t(K(K(x))))))
    body = lam([k0.ty, Y, o], lambda k, y, b: k(lam([P], lambda x: z(y, b, x))))
    root = lam([k0.ty, Y, o], lambda k, y, b: z(y, b, left))
    assert order(body.ty) == order(root.ty) == 5
    assert normal(k0) != normal(k1)
    for i, k in product(range(2), (k0, k1)):
        for a in (body, root):
            term = read(lambda b, g, p: a(k, observer(i, b, g), b), 0)
            assert typed(term) == (a is root or i == 1 or k is k0)
    # Inside, a term on one binary slot is constant or f with two
    # ground leaves after reducing repeats. These are all six tests.
    single = trees((2,))
    assert len(single) == 6
    for t in single:
        for k in (k0, k1):
            def trial(b, g, p):
                def value(f):
                    if isinstance(t, tuple):
                        return f(*((b, p)[j] for j in t[1:]))
                    return (b, p)[t]
                return k(lam([P], value))
            assert typed(read(trial, 1)) == bool(at(t, (L,)))

    # Re-enter a written callback via a supplied constant. On the first
    # visit x=L. At the source it is R. A literal L would lose row 0.
    two = arrow(P, P, o)
    consumer = lam([two], lambda t: t(left, K(K(t(right, left)))))
    swap = lam([P], lambda x: lam([o, o], lambda a, d: x(d, a)))
    nested = lam([consumer.ty, Y, o], lambda k, y, b: k(lam(
        [P, P], lambda x, u: x(u(b, b), z(y, b, swap(x))))))
    assert order(nested.ty) == 5
    for i in range(2):
        assert typed(read(lambda b, g, p: nested(consumer, observer(i, b, g), b), 0))
        for x in (left, right):
            term = read(lambda b, g, p: z(observer(i, b, g), b, swap(x)), 0)
            assert typed(term) == (i == 1 or x is right)
    return 26


def variable_directions():
    # R depends on h (binary), and has slots f (binary), v (unary).
    # At h=D a literal b and a miss supplied by h must stay distinct.
    def evaluate(tree, args, leaf):
        while tree != D:
            choice = args[tree[0]]
            if choice < L:
                return choice
            tree = tree[choice-1]
        return leaf

    def contexts():
        yield lambda h, c, b: c(h, I)
        yield lambda h, c, b: h(c(right, I), c(left, K(b)))
        yield lambda h, c, b: c(h, lam([o], lambda z: c(right, K(z))))
        yield lambda h, c, b: c(left, K(c(h, I)))
        yield lambda h, c, b: c(lam([o, o], lambda a, z: c(K(K(h(a, z))), I)), I)

    inside, before = tables()
    counts = Counter()
    for k in contexts():
        observations = {}
        for h in D, L, R:
            def trial(level, u):
                return typed(read(lambda b, g, p: k(
                    (K(K(b)), None, left, right)[h], callback(u, b, g, p), b), level))
            observations[h] = ({t for t, u in inside.items() if trial(1, u)},
                               {t for t, u in before.items() if trial(0, u)})
        for tree in trees((2, 1, 2), inside=False):
            needed = set()
            for h, (ins, bef) in observations.items():
                shift = sum(bit(*a) for a in PAIRS if evaluate(tree, a+(h,), D))
                for quiet in QUIET:
                    # Marking a leaf works only if a literal leaf was reached.
                    if evaluate(tree, quiet+(h,), H) == D:
                        continue
                    hits = {t for t in before if t >> N == shift and t & bit(*quiet)}
                    if not hits or not hits <= bef:
                        continue
                    counts['admissible'] += 1
                    if quiet[0] != D:
                        needed.add(quiet[0])
                    for j, actual in enumerate(quiet):
                        if actual == D:
                            continue
                        for i in range(L, L+ARITIES[j]):
                            test = sum(bit(*a) for a in PAIRS
                                       if evaluate(tree, a+(h,), int(a[j] in (H, i))))
                            assert test in inside
                            assert (test in ins) == (actual == i)
                            counts['pins'] += 1
            if len(needed) > 1:
                counts['opposite across h'] += 1
    assert counts['opposite across h']
    return counts


def variable_examples():
    # On both trials the higher heads have the same erased values.
    # The first call obtains x from a second call with a different argument.
    two = arrow(P, P, o)
    outer = lam([P, two], lambda h, t: t(left, K(K(t(right, h)))))

    def source(y, x, b):
        return y(lam([P, S], lambda f, v: x(f(b, b), v(b))))

    def supply(i, b, g):
        return lam([C], lambda c: g(lam([o], lambda z:
                   c(K(K((z, b)[i])), K((b, z)[i])))))

    slots = [outer.ty, Y, P, o]
    body = lam(slots, lambda k, y, h, b: k(h, lam([P, P], lambda r, x:
                                                    r(x(b, b), source(y, x, b)))))
    root = lam(slots, lambda k, y, h, b: source(y, h, b))
    assert order(body.ty) == order(root.ty) == 5
    checks = 0
    for index, h, term in product(range(2), (left, right), (body, root)):
        assert typed(read(lambda b, g, p: term(outer, supply(index, b, g), h, b), 0)) == (
            h is (left, right)[index])
        checks += 1

    # A first-order parameter can also force a change of higher source.
    choice = lam([P, Y, Y, o], lambda h, y, u, b:
                 h(source(y, left, b), source(u, right, b)))
    for a, i in product((D, H, L, R), range(2)):
        def instance(b, g, p):
            h = (K(K(b)), K(K(g(I))), left, right)[a]
            silent = lam([C], lambda _: b)
            return choice(h, supply(0, b, g) if i == 0 else silent,
                          supply(1, b, g) if i == 1 else silent, b)
        assert typed(read(instance, 0)) == (a in (H, L + i))
        checks += 1
    return checks


def negative():
    # y0 c = g (lambda z. c (K2 z) (K b)), y1 swaps the hit and miss.
    # Check the complete single-source candidate list before pure removal.
    patterns = ((H, D), (D, H))
    hits = [set(), set()]
    for tree in trees(ARITIES, inside=False):
        def render(t, args, b):
            return b if t == D else args[t[0]](*(render(u, args, b) for u in t[1:]))
        answer = lam([Y, o], lambda y, b: y(lam(
            [P, S], lambda f, v: render(tree, (f, v), b))))
        for i, a in enumerate(patterns):
            def run(b, g, p):
                actual = lam([C], lambda c: g(lam([o], lambda z:
                    c(K(K((b, z)[a[0]])), K((b, z)[a[1]])))))
                return answer(actual, b)
            hit = typed(read(run, 0))
            assert hit == (at(tree, a) == H)
            if hit:
                hits[i].add(tree)
    assert hits[0] and hits[1] and not hits[0] & hits[1]
    return tuple(map(len, hits))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("run without -O")
    print('directions', dict(directions()))
    print('varying a first-order parameter', dict(variable_directions()))
    print('typed extraction checks', positive() + variable_examples())
    print('two incompatible requests, single successes', negative())
