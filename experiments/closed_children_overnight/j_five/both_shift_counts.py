"""Arithmetic of the shifted productive inputs and the meet bound (MS).
Python 3.9 or later, standard library. Run without -O.
"""
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from both_chains import NAMES, cases, gate, request
from both_input_probes import ONE, hit, two
from both_projection import HIT
from bounded_returns import P, b, g, lam, p, validate
from lists_prepare import lower, replace


class Counts(NamedTuple):
    all: int
    total: int
    pairs: int
    upper_total: int
    single: int
    single_pairs: int
    single_upper_total: int
    hit: int


def power(x, n):
    assert n > 0
    a = n*x.total**(n-1)
    return Counts(x.all**n, x.total**n, x.pairs**n, x.upper_total**n,
                  a*x.single, a*x.single_pairs, a*x.single_upper_total,
                  x.hit*x.all**(n-1))


@lru_cache(None)
def tables(types, grounds):
    # Bottom, ground names and a disjoint sum over first subtrees queried.
    n, t, pairs, complete = grounds+1, grounds, grounds, grounds
    single, low, high, hit = 0, 0, 0, grounds
    for i, k in enumerate(types):
        rest = types[:i]+types[i+1:]+((k-1,)*2 if k > 1 else ())
        a = power(tables(tuple(sorted(rest)), grounds+2*(k == 1)), k)
        n += a.all
        t += a.total
        pairs += a.pairs
        complete += a.upper_total
        single += a.single
        low += a.single_pairs
        high += a.single_upper_total
        hit += a.hit
    # Lower component bottom contributes n or t pairs. It has one stop.
    return Counts(n, t, n+pairs, t+complete, single+1, low+n, high+t, hit)


def productive(m):
    return power(tables((m-1,)*2, 0) if m > 1 else tables((), 2), m)


def first_pass(m):
    x = productive(m)
    possible = x.all-x.total
    pairs = x.pairs-x.upper_total
    several = possible-x.single
    budget = possible+pairs-(x.single_pairs-x.single_upper_total)-2*several
    assert x.all-x.hit <= possible <= budget <= pairs
    return x.all-x.hit, possible, pairs, budget


def full(i, value):
    def callback(*f):
        y = f[1-i](value, value)
        return f[i](y, y)
    return lam([P, P], callback)


def shifted_two():
    # Keep one representative for each of the 17 dark readings. There
    # are 36 possible inside inputs after a prescribed first slot.
    arms = tuple(product(ONE[1], repeat=2))
    names = {}
    for w in NAMES:
        mask = sum(hit(gate(w)(*a), 1) << j for j, a in enumerate(arms))
        names[mask] = w
    assert len(names) == 17
    probes = two(1)
    vectors = {}
    for left, right in product(names, repeat=2):
        u = lower(request(names[left], names[right]))
        validate(u, {b})
        mask = sum(hit(u(c), 1) << j for j, c in enumerate(probes))
        assert mask == left | (right << 36) | (1 << 73)
        assert mask not in vectors
        vectors[mask] = replace(u, {b: HIT})
    return names, vectors


def actual(vectors):
    # The full set of two-slot before classes can be traversed cheaply
    # at the two probes. Check independence of the representative used
    # in the dark classification by normalizing the two slot roots.
    probes = two(1)
    full_mask = sum(1 << j for j in (35, 71))
    all_seen, good_seen = set(), set()
    for pair in cases():
        u = request(*pair)
        v = sum(hit(u(c), 1) << j for j, c in enumerate(probes))
        all_seen.add(v)
        if any(hit(u(full(i, b)), 0) for i in range(2)):
            assert v & full_mask != full_mask
            good_seen.add(v)
    assert all_seen == set(vectors)
    assert good_seen == {v for v in all_seen if v & full_mask != full_mask}
    assert (len(all_seen), len(good_seen)) == (289, 145)
    print('all and possibly solvable shifts', len(all_seen), len(good_seen))

    for v, u in vectors.items():
        validate(u, {g})
        # Replacement of all spare names preserves every inside result.
        assert all(hit(u(c), 1) == (v >> j & 1) for j, c in enumerate(probes))
        for i in range(2):
            assert hit(u(full(i, b)), 0) == (not (v >> (35+36*i) & 1))
            answer = u(full(i, u(full(1-i, b))))
            assert hit(answer, 0) == (v in good_seen)
    for i in range(2):
        assert sum(hit(u(full(i, b)), 0) for u in vectors.values()) == 85
    print('two full probes in both orders, positive and negative controls', 2*len(vectors))
    return good_seen


def unsplit(names):
    # All 17 readings after a fixed root slot. Each of the two
    # subtrees of that root is either a hole or has two holes.
    # This leaves four probe shapes.
    def index(left, right):
        return 6*left+right

    def tests(x, y):
        top = 1 << index(5 if x else 1, 5 if y else 1)
        singles = sum(1 << index(a, 2 if y else 0) for a in ((4, 3) if x else (1,)))
        singles += sum(1 << index(2 if x else 0, a) for a in ((4, 3) if y else (1,)))
        return top, singles

    probes = [tests(x, y) for x, y in product(range(2), repeat=2)]
    # Visit every nonempty subset of the 17 readings by adding a
    # final member. A probe splits if its all-hit setting works but
    # no individual hole works on every reading.
    shared = [(1 << 36)-1]
    for v in names:
        shared += [x & v for x in shared]
    yes = 0
    for value in shared[1:]:
        split = any(value & top and not value & pins for top, pins in probes)
        assert split == (value not in names)
        yes += not split
    assert len(shared) == 2**17
    print('nonempty families at one root, unsplit', len(shared)-1, yes)


def check_order(names, vectors, possible):
    # Each non-total reading in one of the two factors has one stop,
    # because every subsequent question has exactly one continuation.
    for left, right in product(names, repeat=2):
        v = (1 << 73) | left | (right << 36)
        assert v in vectors
        assert (v not in possible) == bool((left & right) >> 35)
    sizes = {x: sum(x & v == x for v in possible) for x in possible}
    multi = {x for x in possible if x & ((1 << 35) | (1 << 71)) == 0}
    assert len(possible)-len(multi) == productive(2).single
    budget = len(possible)+sum(max(0, sizes[x]-2) for x in multi)
    pairs = sum(sizes.values())
    assert (pairs, budget) == first_pass(2)[2:] == (1089, 920)
    print('comparable pairs and meet bound', pairs, budget)


def counts():
    assert first_pass(1) == (1, 1, 1, 1)
    assert first_pass(2) == (85, 145, 1089, 920)
    assert first_pass(3) == (204303685314405120155313331429953,
                             1209963883550693063974656340827745,
                             367929689238141825572443386069856231468555,
                             367929686029345974245500067076172960455594)
    for m in range(1, 4):
        print(m, productive(m))
        print('one call, possible, pairs, meet bound', *first_pass(m))
    print('digits in four-slot bound', len(str(first_pass(4)[-1])))


if __name__ == '__main__':
    counts()
    readings, shifted = shifted_two()
    unsplit(readings)
    check_order(readings, shifted, actual(shifted))
