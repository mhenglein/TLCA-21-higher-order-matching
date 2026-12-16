"""All productive dark supplies at C = binary -> unary -> ground.

Joint tables, not enumeration by size. See catalogue.md for exhaustiveness.
The optional terms for each table use the typed constructors in ../check.py.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from ray import family, mask
from rows import (ALL, C, I, K, N, PAIRS, Y, at, callback, check_row, lam,
                  left, o, order, read, right, subset, tables)


INSIDE, BEFORE = tables()
QUIET = tuple(x for x in PAIRS if 1 not in x)
PINS = tuple(x for x in PAIRS if 1 in x)
X = 2  # In an open expression. Slot projections in the calculation start at 3.


def erase(tree):
    if isinstance(tree, int):
        return 0
    slot, children = tree
    return slot, tuple(erase(t) for t in children)


def groups():
    """For each first slot, return (actual table, table with the hits erased)."""
    seen = set()
    for trees in family():
        cells = {mask(t, PAIRS): mask(erase(t), PAIRS) for t in trees[2:]}
        assert len(cells) == len(trees) - 2 and not seen.intersection(cells)
        seen.update(cells)
        yield [(t, t >> N) for t in BEFORE if t >> N in cells] + list(cells.items())
    assert seen | {0, ALL} == set(INSIDE)


def apply(cells, u, v):
    """Return b/miss, hit or free X, at each callback in one group."""
    out = []
    for (actual, dark), a, d in zip(cells, u, v):
        # In this probe b and the former hit both mean miss.
        if (a == X or d == X) and dark & at(max(0, a-1), max(0, d-1)):
            out.append(X)
        else:
            # With X replaced by b we need only the unshifted bit.
            i, j = (x if x < X else 0 if x == X else x-1 for x in (a, d))
            out.append(int(bool(actual & at(i, j))))
    return tuple(out)


def options(terms, arity):
    out = {}
    for t, e in terms.items():
        for i in range(X, X+arity+1):
            u = tuple(i if a == X else a for a in t)
            out.setdefault(u, (e, i))
    return out


def closure(cells):
    terms = {(0,)*len(cells): 'b', (X,)*len(cells): 'X'}
    while True:
        n = len(terms)
        us, vs = options(terms, 2), options(terms, 1)
        for (u, a), (v, d) in product(us.items(), vs.items()):
            terms.setdefault(apply(cells, u, v), (a, d))
        if n == len(terms):
            return terms, (us, vs)


def outer(cells, slots, literal):
    def allowed(q, i):
        return [(u, a) for u, a in q.items() if X not in u and
                (i == 0 or all(x == i+1 for x in u))]

    out = {}
    for (u, a), (v, d) in product(*(allowed(q, i) for q, i in zip(slots, literal))):
        out.setdefault(apply(cells, u, v), (a, d))
    return out


def catalogue():
    """The two maps are indexed by the tables in rows.py, separately by level."""
    data = []
    for cells in groups():
        terms, slots = closure(cells)
        data.append((cells, slots, len(terms), sum(X not in t for t in terms)))
    assert [x[-2:] for x in data] == [(22, 17), (8, 6)]
    assert [len(x[0]) for x in data] == [41, 15]
    seen = set()
    expected = [(17, 6), (17, 5), (8, 6), (1, 1), (8, 6), (1, 1)]
    for literal, counts in zip(QUIET, expected):
        fs, hs = [outer(cells, slots, literal) for cells, slots, _, _ in data]
        assert (len(fs), len(hs)) == counts
        for (u, a), (v, d) in product(fs.items(), hs.items()):
            before = {t: int(bool(t & at(*literal))) for t in BEFORE if t >> N == 0}
            inside = {0: 0, ALL: 1}
            for t, (cells, _, _, _) in zip((u, v), data):
                for bit, (c, _) in zip(t, cells):
                    assert bit in (0, 1)
                    (inside if c <= ALL else before)[c] = bit
            signature = tuple(before[t] for t in BEFORE) + tuple(inside[t] for t in INSIDE)
            assert signature not in seen
            seen.add(signature)
            yield before, inside, (literal, a, d)
    assert len(seen) == 285


def print_supply(code, b):
    literal, a, d = code

    def supply(c):
        def term(e, free):
            if e == 'b':
                return b
            if e == 'X':
                assert free is not None
                return free
            return c(slot(e[0], 2, free), slot(e[1], 1, free))

        def slot(pair, arity, free):
            e, bind = pair
            return lam([o]*arity, lambda *v: term(e, free if bind == X else v[bind-X-1]))

        def combined(k, arity):
            if literal[k]:
                return [None, None, left, right][literal[k]] if not k else I
            # Both alternatives may use parameters of this same outer lambda.
            def body(*v):
                def arm(pair):
                    e, bind = pair
                    return term(e, None if bind == X else v[bind-X-1])
                return c(K(K(arm(a[k]))), K(arm(d[k])))
            return lam([o]*arity, body)
        return c(combined(0, 2), combined(1, 1))
    y = lam([C], supply)
    assert y.ty == Y and order(y.ty) == 4
    return y


def typed(code, before, inside):
    for level, (bits, cbs) in enumerate([(before, BEFORE), (inside, INSIDE)]):
        for t, u in cbs.items():
            def test(b, g, p):
                return print_supply(code, b)(callback(u, b, g, p))
            check_row(read(test, level), bool(bits[t]))


@lru_cache(None)
def moves(win, t):
    """Inclusion-minimal shifted lists for each fixed continuing test."""
    hit = [d for d in QUIET if t & at(*d)]
    pins = [x for x in PINS if t & at(*x, 1)]
    out = []
    for d in hit:
        ok = []
        for val in range(1 << len(pins)):
            if any((val & k) == k for k in ok):
                continue
            used = tuple(a for i, a in enumerate(pins) if val & (1 << i))
            low = at(*d) + sum(at(*a, 1) for a in used)
            if all(n in win or not subset(low, n) for n in BEFORE):
                out.append((d, used))
                ok.append(val)
    assert out
    return tuple(out)


def conflict(d, used):
    return d[0] >= 2 and (5-d[0], 1) in used


def failures(before):
    win = frozenset(t for t in BEFORE if before[t])
    return {t: moves(win, t) for t in win if all(conflict(*m) for m in moves(win, t))}


def probe(j, extra, level):
    """f with the hit at j, the other child b or h b."""
    return sum(at(f, h, l) for l in range(2-level) for f, h in PAIRS
               if f == 1 or (f == j and not l) or
               (extra and f == 5-j and h == 1))


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    patterns, projected = Counter(), set()
    hits = 0
    for before, inside, code in catalogue():
        typed(code, before, inside)
        fail = failures(before)
        patterns[len(fail)] += 1
        hits += sum(before.values())
        projected.add(tuple(inside[t] for t in INSIDE))
        flags = []
        for j in (2, 3):
            gap = []
            for level, data in enumerate((before, inside)):
                x, y = [probe(j, k, level) for k in (False, True)]
                gap.append(data[y] and not data[x])
            assert gap[0] == gap[1]
            if gap[0]:
                flags.append(j)
                assert probe(j, True, 0) in fail
        assert len(flags) == int(bool(fail))
    assert len(projected) == 44
    assert patterns == {0: 115, 2: 34, 4: 68, 6: 68}
    assert hits == 4180 and sum(i*n for i, n in patterns.items()) == 748
    print('PASS: 285 joint productive tables, 44 inside, 19665 typed applications')
    print('Before hits', hits, 'forced disagreements 748, profiles', sorted(patterns.items()))


if __name__ == '__main__':
    main()
