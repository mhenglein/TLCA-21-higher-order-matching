"""An independent finite check of two menus used around Theorem 23.1.

Compute all joint observations of a dark callback on fixed binary tuples.
A dark long body is b or a slot applied to two such bodies. The least
closure therefore covers every depth. Retain syntax only for separate
checks on the actual terms. No enumeration of higher-order solutions.
"""
from collections import Counter

import word_roundtrip as W
from bounded_returns import I, P, b, g, lam, p, validate
from lists_fields import fields, test
from lists_prepare import check
from lists_replay import dark, pinned
from uniform import supply


def observations(inputs):
    """One vector across all tuples, including both modes and all fields."""
    m = len(inputs[0])
    assert all(len(row) == m and set(row) <= set("DHLR") for row in inputs)
    have = {(False,)*len(inputs): None}
    while True:
        prev = tuple(have)
        for j in range(m):
            for l in prev:
                for r in prev:
                    out = tuple({"D": False, "H": True, "L": a, "R": c}[row[j]]
                                for row, a, c in zip(inputs, l, r))
                    if out not in have:
                        have[out] = (j, have[l], have[r])
        if len(prev) == len(have):
            break

    def term(node, slots):
        if node is None:
            return b
        i, l, r = node
        return slots[i](term(l, slots), term(r, slots))

    for bits, tree in have.items():
        C = lam([P]*m, lambda *slots: term(tree, slots))
        validate(C, {b})
        abc = {"D": W.k2(b), "H": W.k2(p), "L": W.L, "R": W.R}
        for row, hit in zip(inputs, bits):
            check(C(*(abc[q] for q in row)), 1, hit)
        yield dict(zip(inputs, bits)), C


def field_menu(k, stats):
    cols = range(k)
    masks = range(1 << k)
    outer = "LD" + "D"*k, "LH" + "D"*k
    inner = ["RL" + "".join("H" if mask >> j & 1 else "D" for j in cols)
             for mask in masks]
    supplies = []
    for mask in masks:
        F = fields(tuple(g(I) if mask >> j & 1 else b for j in cols))
        supplies.append(supply((F.ty, b.ty), (F, b), b))
    supports, omissions = set(), set()
    for value, C in observations(list(outer) + inner):
        stats["field_vectors"] += 1
        assert not value[outer[0]]
        outcomes = 0
        for mask in masks:
            payload_hit = value[inner[mask]]
            hit = value[outer[int(payload_hit)]]
            check(supplies[mask](C), 0, hit)
            stats["field_applications"] += 1
            outcomes |= int(hit) << mask
            for j in cols:
                if not mask >> j & 1:
                    continue
                tests = (value[outer[1]], value[inner[1 << j]])
                assert not all(tests) or hit
                if mask == 1 << j and not hit and sum(tests) == 1:
                    omissions.add((j, tests.index(False)))
        supports.add(outcomes)
    assert omissions == {(j, i) for j in cols for i in (0, 1)}
    stats["field_omissions"] += len(omissions)
    for requests in range(1 << len(masks)):
        direct = any(all(mask >> j & 1 for mask in masks if requests >> mask & 1)
                     for j in cols)
        computed = any((requests & ~s) == 0 for s in supports)
        assert computed == direct
        stats["sets"] += 1
        stats["positive"] += int(computed)

    # A different successful term can get its hit from a nested call.
    # These two tests are sufficient. They need not hold of that term.
    for j in cols:
        Y = supplies[1 << j]
        def constant(y):
            return lam([P]*(k+2), lambda *_: y(test(j, k, b)))
        answer = lam([Y.ty], lambda y: y(constant(y)))
        validate(answer, {b})
        check(answer(Y), 0, True)
        for row in (outer[1], inner[1 << j]):
            abc = {"D": W.k2(b), "H": W.k2(p), "L": W.L, "R": W.R}
            check(constant(Y)(*(abc[q] for q in row)), 1, False)
        stats["nested_successes"] += 1


def split_menu(stats):
    inputs = ["LDD", "LHD", "RLD", "RLH", "RDL", "RHL",
              "RRD", "RRH", "RDR", "RHR"]
    omissions = set()
    for value, C in observations(inputs):
        stats["split_vectors"] += 1
        for i, d in enumerate("LR"):
            assert not value["LDD"] and not value["R"+d+"D"]
            tests = value["LHD"], value["R"+d+"H"], value["RH"+d]
            # Check both nested operators by actual typed application.
            check(W.packed(W.supply(i, g), W.bad(g))(C), 0, all(tests))
            check(W.packed(pinned(i, g(I)), b)(C), 0, all(tests))
            stats["split_applications"] += 2
            if sum(tests) == 2:
                omissions.add((i, tests.index(False)))
    assert len(omissions) == 6
    stats["split_omissions"] += len(omissions)


def distinguish(stats):
    # Even denotable callbacks see the extra call on the changed row.
    for w, hit in enumerate((g(I), p)):
        for i in (0, 1):
            xy = (hit, b) if i == 0 else (b, hit)
            n = lam(W.TYPES, lambda x, y, u: u(y(*xy)))
            check(W.edited(W.dark(i, b), b)(n), w, False)
            check(W.edited(dark(i, b), b)(n), w, True)
            stats["changed_results"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    totals = Counter()
    for k in (1, 2, 3):
        field_menu(k, totals)
    split_menu(totals)
    distinguish(totals)
    print(dict(sorted(totals.items())))
