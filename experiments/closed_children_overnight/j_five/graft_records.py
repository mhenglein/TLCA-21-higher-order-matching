"""Section 36. Graft one typed derivation into its proper ancestor.

Python 3.9+, no installation. The term fixtures use ../check.py. Compute
the costs by enumerating cuts, independently of bounded_returns.compress.
The example is of a local goal, not a lower bound at the root of a list.
"""
from itertools import permutations, product

from bounded_returns import (BEFORE, INSIDE, D, H, LOCAL, G, I, K, S, arrow,
                             compress, g, lam, normal, o, order, p, run, validate)


def slot(s):
    return arrow(*([o]*s), o)


def project(s, i):
    return lam([o]*s, lambda *args: args[i])


def apply_x(x, s, pair, q, k, b):
    return x(*(q if j == pair[0] else k if j == pair[1] else b for j in range(s)))


def demand(s, pair):
    # The same ground goal after selecting its old columns.
    rows = ((0, LOCAL, (H, D, 2+pair[0])),
            (1, LOCAL, (D, H, 2+pair[1])),
            (2, 1, (D, D, 2+pair[0])))
    return (0, 0, s), rows


def moves(rows):
    # y has a single callback with one unary slot. The two dark
    # W's use the sufficient menu c I and c (K p), keeping both
    # tests even though the second one would be redundant.
    at_f = []
    for i, src, xs in rows:
        if src == LOCAL:
            at_f.append((i, LOCAL, xs+(2,)))
        erased = tuple(D if a == H else a for a in xs)
        at_f.append((i, LOCAL, erased+(H,)))
    assert len(at_f) == 5
    assert [i for i, _, _ in at_f] == [0, 0, 1, 1, 2]
    assert all(xs.count(H) == 1 for _, _, xs in at_f)
    return tuple(at_f)


def route(rows, pair, left, right):
    # Split using the *actual* arm number. Check the chosen child hits.
    sizes = [0, 0]
    for _, src, xs in rows:
        assert src == LOCAL
        branch = pair.index(xs[2]-2)
        assert xs[(left, right)[branch]] == H
        sizes[branch] += 1
    return len(rows), tuple((n, ()) for n in sizes if n)


def subtree(rows, pair):
    fs = moves(rows)
    quiet = [r for r in fs if r[2][-1] != H]
    assert all(xs[-1] == 2 for _, _, xs in quiet)
    return (2, ((len(fs), (route(quiet, pair, 0, 1),)),))


def cuts(tree):
    # All sums over antichains, including the empty cut.
    n, children = tree
    return {n} | {sum(p) for p in product(*(cuts(child) for child in children))}


def records(s, old, t, new):
    a, rs = demand(s, old)
    b, us = demand(t, new)
    first, lookup = compress(a, rs)
    last, lookup2 = compress(b, us)
    assert first == last and (2, old) in lookup and (2, new) in lookup2
    saved = tuple((i, src, xs+(2+new[int(i == 1)],)) for i, src, xs in rs)
    assert compress(a+(t,), saved)[0] == last
    assert compress(a+(1,), moves(rs))[0] == compress(b+(1,), moves(us))[0]
    # At the other argument of the earlier global, *every* row
    # acquires a fresh pin. The old splitting column is needed there.
    ds = []
    for i, _, xs in rs:
        pins = (D, H) if i == 1 else (H, D)
        ds.append((i, LOCAL, (D, D, xs[2])+pins))
    sibling = route(ds, old, 3, 4)
    assert sibling == (3, ((2, ()), (1, ())))
    before = (2, (subtree(us, new), sibling))
    after = subtree(rs, old)
    assert max(cuts(before)) == 8 and max(cuts(after)) == 5
    # An unrelated sibling outside the graft keeps its cost.
    assert max(cuts((1, (before, sibling)))) == 11
    assert max(cuts((1, (after, sibling)))) == 8
    # A noninjective arm map cannot be justified by this record.
    if new == (0, 1):
        assert compress(*demand(t, (0, 0)))[0] != first


def witness(s, old, t, new, row, graft, wrong):
    # F_i c d = d (c pi_i) b or d b (c pi_i).
    # y is W on the local rows and the before source on row 2.
    # The ancestor uses F and two callbacks. Its first child's
    # proof uses y and the *new* variable. After grafting y is
    # the head at the ancestor and we must use the old variable.
    fty = arrow(arrow(slot(t), o), slot(2), o)
    yty = arrow(arrow(S, o), o)
    assert order(arrow(fty, yty, o)) == 5

    def body(b, g, p):
        index = int(row == 1)
        x = project(s, old[index])
        q, k = (p if row == 0 else b), (p if row == 1 else b)
        proj = project(t, new[index])

        def bridge(c, d):
            return d(b, c(proj)) if index else d(c(proj), b)
        F = lam([arrow(slot(t), o), slot(2)], bridge)
        y = (lam([arrow(S, o)], lambda c: g(lam([o], lambda v: c(K(v)))))
             if row == 2 else lam([arrow(S, o)], lambda c: c(K(c(I)))))

        def child(v, size, pair):
            return y(lam([S], lambda h: h(apply_x(v, size, pair, q, k, b))))
        if graft:
            return child(x, s, old[::-1] if wrong else old)
        c = lam([slot(t)], lambda v: child(v, t, new))
        d = lam([o, o], lambda u, v: apply_x(x, s, old, u, v, b))
        return F(c, d)
    term = lam([o, G, o], body)
    validate(term, set())
    ref = lam([o, G, o], lambda b, g, p: g(I) if row == 2 else p)
    return normal(term) == normal(ref)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    arities = [(s, pair) for s in range(2, 6) for pair in permutations(range(s), 2)]
    cases = count = changed = rejected = 0
    for (s, old), (t, new) in product(arities, repeat=2):
        records(s, old, t, new)
        cases += 1
        changed += s != t
        for r in range(3):
            for graft in (False, True):
                assert witness(s, old, t, new, r, graft, False)
                count += 1
            if r != 2:
                assert not witness(s, old, t, new, r, True, True)
                rejected += 1
    # No callbacks. Include both the empty-list and zero-cost cases.
    assert run((), (), 0).minimum == 0
    assert run((), (), 0, pure=True).status == "EMPTY_AT_CAP"
    assert run((o,), ((BEFORE, (g(I),)), (INSIDE, (p,))), 0, pure=True).minimum == 0
    print(cases, "paired records,", changed, "different arities,", count,
          "typed successes,", rejected, "wrong maps rejected, cuts 8 -> 5, 11 -> 8")


if __name__ == "__main__":
    main()
