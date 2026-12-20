"""Typed controls for the general (productive) part of §23.3. Python 3.9+."""
from itertools import product

from bounded_returns import (G, I, P, arrow, b, fst, g, lam, normal, o, order,
                             p, snd, validate)
from least_tables import observe
from lists_prepare import check, replace
from prefix_orders import chain, select, supply
from uniform import const, prefix, pull

C = arrow(P, P, o)
U = arrow(C, o)


def callbacks():
    # Include both projections, a g-head miss, a g-head hit and b.
    fields = (fst, snd, const(b), const(g(I)), const(g(lam([o], lambda _: b))))
    for x, z in product(fields, repeat=2):
        yield lam([C], lambda c: c(x, z))
    # Two re-entries, including an actual formal ground argument of the slot.
    yield lam([C], lambda c: c(lam([o, o], lambda a, v: c(const(v), fst)),
                               lam([o, o], lambda a, v: c(snd, const(a)))))
    # The callback is used also under the observer.
    yield lam([C], lambda c: c(const(g(lam([o], lambda v: c(snd, const(v))))),
                               const(c(const(g(I)), fst))))
    yield supply(select((0, 1)))
    yield supply(select((1, 0)))


def productive():
    def apply(t, z):
        return t(lam([P, P], lambda *_: z))

    good = tuple(callbacks())
    ignores = lam([C], lambda _: g(I))
    bad = (ignores, lam([C], lambda _: b),
           lam([C], lambda c: g(lam([o], lambda v: c(const(v), const(b))))))
    identity = normal(lam([o, G, o], lambda z, h, v: v))
    for y in good+bad:
        validate(y, {b, g})
        assert y.ty == U and order(arrow(U, o)) == 5
        raw = lam([o, G, o], lambda z, h, v: apply(replace(y, {b: z, g: h}), v))
        open_id = normal(raw) == identity
        tests = [observe(apply(y, v), w) == ok for w, z in ((0, g(I)), (1, p))
                 for v, ok in ((b, False), (z, True))]
        assert open_id == all(tests) == tests[-1] == (y in good)
        check(apply(y, p), 1, open_id)
    # The before hit alone is insufficient. Padding b by this call changes it.
    check(apply(ignores, g(I)), 0, True)
    check(apply(ignores, b), 0, True)
    check(apply(ignores, p), 1, False)
    print('productivity controls', len(good), 'positive,', len(bad), 'negative')
    return good


def exchange(ys):
    n = 0
    for y, w in product(ys, (0, 1)):
        hit = p if w else g(I)
        for x, old in product((fst, snd, const(b), const(hit)), repeat=2):
            def first(a, v):
                return old(a(b, hit), v(hit, b))

            def second(a, v):
                return a(old(v(hit, b), b), hit)

            lhs = x(y(lam([P, P], first)), y(lam([P, P], second)))
            rhs = y(lam([P, P], lambda a, v: x(first(a, v), second(a, v))))
            expected = observe(lhs, w)
            check(lhs, w, expected)
            check(rhs, w, expected)
            check(y(lam([P, P], lambda *_: rhs)), w, expected)
            n += 1
    assert n == 928
    print('exchange and padding tests', n)


def prune(node, seen):
    """Restrict only the repeated physical name on this path."""
    head, children = node
    if not children:
        return node
    if head in seen:
        return prune(children[seen[head]], seen)
    return head, tuple(prune(child, {**seen, head: i})
                       for i, child in enumerate(children))


def print_tree(node, blocks, z):
    head, children = node
    if not children:
        assert head == 1
        return z
    r, j = divmod(head-2, 2)
    return blocks[r][j](*(print_tree(u, blocks, z) for u in children))


def rewrites(ys):
    def body(y, z):
        def outer(x, w):
            left = y(lam([P, P], lambda u, v: w(u(x(v(z, z), z), z), z)))
            right = y(lam([P, P], lambda u, v: u(z, y(lam(
                [P, P], lambda a, h: x(z, a(h(z, z), v(z, z))))))))
            return x(left, right)
        return y(lam([P, P], outer))

    original = lam([U, o], body)
    t, d = pull(2, original)
    raw = normal(t)[1]
    for _ in range(d):
        assert raw[0] == 0
        raw, = raw[1]
    pruned = prune(raw, {})
    assert d == 3 and raw != pruned
    short = prefix(2, d, lambda fs, z: print_tree(pruned, fs, z))
    for y in ys:
        actual = observe(original(y, b), 0)
        for term in (original, t, short):
            check(term(y, b), 0, actual)

    # Check sibling directions and two binders occupying the same slot number.
    leaf = 1, ()
    xy = (2, ((2, ((4, (leaf, leaf)), leaf)), (2, (leaf, (5, (leaf, leaf))))))
    trimmed = prune(xy, {})
    assert trimmed == (2, ((4, (leaf, leaf)), (5, (leaf, leaf))))
    total = 0
    for w in (0, 1):
        fields = fst, snd, const(b), const(p if w else g(I))
        for a, u, c, v in product(fields, repeat=4):
            fs = ((a, u), (c, v))
            expected = observe(print_tree(xy, fs, b), w)
            check(print_tree(trimmed, fs, b), w, expected)
            total += 1
    # Merging by slot number across blocks would lose the second order.
    both = ((0, 0), (0, 1), (1, 1), (1, 0))
    y = supply(select((1, 0)))
    check(chain(2, 2, both)(y, b), 0, True)
    check(chain(2, 2, both[:2])(y, b), 0, False)
    print('unequal branches', len(ys), 'physical-slot pruning tests', total)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    samples = productive()
    exchange(samples)
    rewrites(samples)
