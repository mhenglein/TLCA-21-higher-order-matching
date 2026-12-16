"""Small checks for forks.md. No imports outside the branch and standard library."""
from collections import Counter
from itertools import product

from anchor import anchors
from catalogue import BEFORE, INSIDE, catalogue, moves
from replay import I, K, S, lam, o
from rows import N, P, at, left, mask, read, right, shift
from support import check_row

D, H, L, R = range(4)


def range_pairs():
    """Before table and head-only table with old forbidden positions erased."""
    top = (1 << N) - 1
    terms = {(0, 0)}
    for t in INSIDE:
        test = mask(lambda i, j: t & at(shift(i), shift(j)))
        terms.add((test, top))   # g(lambda x.T) and g I

    def both(a):
        return a + (a << N)
    b, i = (both(mask(lambda u, v: v == k)) for k in (1, 2))
    a, l, r = (both(mask(lambda u, v: u == k)) for k in (1, 2, 3))
    while True:
        old = list(terms)
        for x, z in old:
            terms.add((x, 0))    # An old variable projects to x, erased to miss.
            terms.add((b | (i & x), b | (i & z)))
            for y, w in old:
                terms.add((a | (l & x) | (r & y), a | (l & z) | (r & w)))
        if len(terms) == len(old):
            assert {x for x, _ in terms} == set(BEFORE)
            return terms


def inheritance():
    pairs = range_pairs()
    n = 0
    for a, _, _ in catalogue():
        win = frozenset(t for t in a if a[t])
        for x, z in pairs:
            if a[x] and a[z]:
                for d, _ in moves(win, x):
                    assert z & at(*d)
                    n += 1
    print("old cuts, continuations", len(pairs), n)
    assert (len(pairs), n) == (230, 16500)


def example():
    """The three-request obstruction of anchor.md, including a common upper bound."""
    (X, B, _) = anchors()
    for t in INSIDE:
        # On the erased tuple of the third request y c = c L (K (c R I)).
        y = bool(t & at(L, int(bool(t & at(R, L)))))
        assert not (X[L][1][t] or B[1][t]) or y

    def rows(b, g, p):
        z, dead = K(b), K(K(b))
        yield lambda c: c(left, z), lam([P, S], lambda f, h: g(lam([o], lambda x: f(x, b))))
        yield lambda c: c(dead, I), lam([P, S], lambda f, h: g(h))
        yield (lambda c: c(left, K(c(right, I))),
               lam([P, S], lambda f, h: h(g(lam([o], lambda x: f(b, x))))))
    for i in range(3):
        def call(*args):
            y, c = list(rows(*args))[i]
            return y(c)
        check_row(read(call, 0), True)
    print("upper bound", len(INSIDE), "inside arguments, three successes")


# Four binary and one unary local.  Column 3 is not read in the tree.
# The first row supplies the globals for the illustrated erased tree.
PROFILES = ((L, R, R), (D, L, R), (L, D, R), (R, L, D), (L, L, L))
TYPES = (P, P, P, P, S)
OLD = tuple(zip(*PROFILES))


def node(i, *children):
    assert len(children) == (1 if TYPES[i] == S else 2)
    return i, children


def raw(end):
    """Repeated readings include old variable 2 on both sides of a split."""
    def tail():
        return node(4, node(2, end, 0))
    return node(0, tail(), node(1, tail(), tail()))


def value(tree, assignment):
    while isinstance(tree, tuple):
        i, sons = tree
        v = assignment[i]
        if v < L:
            return v
        tree = sons[v-L]
    return tree


def print_tree(tree, b, p, names):
    if isinstance(tree, int):
        return p if tree else b
    i, sons = tree
    return names[i](*(print_tree(s, b, p, names) for s in sons))


def lower(t):
    """The table substitution. First choose the split, then the unary line.

    0,1   first F and second G
    2,3,4 three copies of variable 4, one per terminal region
    5,6   unary uses of 2 on left, right-right
    7,8   h and the unused root representative for 3
    """
    f, g, u, v, w, x, y, h, unused = t

    def sel(i, a, d):
        return i if i < L else a if i == L else d

    def unary(i, j):
        return i if i < L else j

    return (f, sel(f, h, g), sel(f, unary(x, L), sel(g, h, unary(y, R))),
            unused, sel(f, u, sel(g, v, w)))


def print_lower(names):
    f, g, u, v, w, x, y, h, unused = names
    # Off the right route variable 1 has no obligation. Use h there.
    return (f, lam([o, o], lambda a, d: f(h, g(a, d))),
            lam([o, o], lambda a, d: f(x(a), g(h, y(d)))),
            unused, lam([o], lambda z: f(u(z), g(v(z), w(z)))))


def print_entry(t, a, b, p):
    miss, hit = (K(b), K(p)) if t == S else (K(K(b)), K(K(p)))
    return (miss, hit, I if t == S else left, right)[a]


def valuation(row):
    f, g, x, _, u = row
    # On returns, the spare implementation of h answers all rows.
    # The old variable 1 is needed on the right route only.
    gprime = f if f != R else g
    return (f, gprime, u, u, u, x if x < R else H,
            x if x < L else L if x == R else H, H, D)


def templates(end):
    # 0 and 1 mark the two splits. The successful right-left leaf is h.
    u = ((0, L), (2, L), (5, L))
    v = ((0, R), (1, L), (3, L))
    w = ((0, R), (1, R), (4, L), (6, L))
    result = set()
    for line, good in ((u, end), (v, True), (w, False)):
        t = [D]*9
        t[7] = H
        for k, action in line:
            t[k] = H
            result.add(tuple(t))
            t[k] = action
        if good:
            result.add(tuple(t))
    return result


def covers(actual, required):
    return all(a == H or r == D or a == r for a, r in zip(actual, required))


def deletion():
    # Each line has one or two unary names. Try all subsets of the five.
    # A deleted name acts as identity in the shortened tree at each use.
    total = 0
    for end in (0, 1):
        for keep in product((False, True), repeat=5):
            for t in templates(end):
                # A hit at a deleted site is not a test of the shorter tree.
                if any(not bit and v == H for bit, v in zip(keep, t[2:7])):
                    continue
                mapped = t[:2] + tuple(v if bit else L for bit, v in zip(keep, t[2:7])) + t[7:]
                assert covers(mapped, t)
                assert value(raw(end), lower(mapped)) == H
                total += 1
    print("inserted unary passes", total)
    return total


def test_splits():
    # Before, P for 1 is made total by projecting L on the other side.
    # Erasing the old partials leaves column 0 as the only binary one.
    rows = ((L, L, L, D, D, L, D, D, R),
            (R, L, D, L, D, D, D, D, L),
            (R, R, D, D, L, D, L, D, D))
    for i, t in enumerate(rows):
        assert lower(t) == OLD[i]
        out = lower(t[:-1] + (D,))
        assert out[0] == OLD[i][0] and out[-1] == L and out[3] == D

    allowed = tuple(product(range(4), range(4), range(4), range(4), range(3)))
    kinds = (P, P, S, S, S, S, S, o, P)
    seen = Counter()
    for end in (0, 1):
        tree = raw(end)
        req = templates(end)
        assert all(value(tree, lower(t)) == H for t in req)
        for row in allowed:
            t = valuation(row)
            yes = value(tree, row)
            changed = value(tree, lower(t))
            assert changed >= yes
            assert bool(changed) == any(covers(t, demand) for demand in req)
            seen[yes, changed] += 1

            # The 4th original column is unused. Quote one of the four cases.
            if row[3]:
                continue

            def build(b, g, p):
                ns = [print_entry(k, entry, b, p) if k != o else p
                      for k, entry in zip(kinds, t)]
                return print_tree(tree, b, p, print_lower(ns))
            check_row(read(build, 1), bool(changed))

    print("nested splits", sorted(seen.items()))
    return seen


if __name__ == '__main__':
    inheritance()
    example()
    assert test_splits() == {(0, 0): 736, (0, 1): 56, (1, 1): 744}
    assert deletion() == 384
