"""Check every positive subset in the section 23.1 example through depth seven.

Compute costs directly from all fixed written chains. The proposed formula
does not prune the search. Standard library, Python 3.9+.
"""
from collections import Counter

from basis_cost import choices, costs, minimal, profiles
from basis_five import (LABELS, P, Q, Y, Z, downset, hits, request, signature,
                        support, term, words)
from bounded_returns import b, lam, normal, o, require
from lists_prepare import lower, replace


def mask(keys):
    return sum(1 << LABELS.index(k) for k in keys)


def submasks(bits):
    n = bits
    while True:
        yield n
        if not n:
            return
        n = (n-1) & bits


def offers(word):
    """Minimal peak on each subset of this word's support.

    A row with a zero profile can be kept or skipped for free. Other
    indices are independent. For each subset add their profiles pointwise
    at the same written depths. Keep all incomparable sums.
    """
    empty = (0,)*len(word)
    sums = {0: {empty}}
    free = live = 0
    t = term(word)
    for j, key in enumerate(LABELS):
        options = costs(word, [key])
        w, args = request(key)
        assert hits(t(*args), w) == bool(options), (word, key)
        if not options:
            continue
        live |= 1 << j
        if empty in options:
            free |= 1 << j
        else:
            for s, prev in list(sums.items()):
                sums[s | (1 << j)] = minimal({tuple(a+b for a, b in zip(x, y))
                                               for x in prev for y in options})
    assert live == mask(support(word))
    profiles.cache_clear()
    choices.cache_clear()
    return free, tuple((s, min(map(max, vs))) for s, vs in sums.items())


def add(best, offer):
    free, table = offer
    for part in submasks(free):
        for fixed, price in table:
            key = part | fixed
            if key not in best or best[key] > price:
                best[key] = price


def formula(h):
    best = dict.fromkeys(downset([support(Z)]), 0)
    if h >= 2:
        best.update(dict.fromkeys(downset([support(P)]), 0))
    if h < 3:
        return best
    m = (h-1)//2
    for key in submasks(mask(support(Q))):
        if key in best:
            continue
        s = [k for i, k in enumerate(LABELS) if key & (1 << i)]
        a = sum(w == 0 and y in 'WV' for w, y, _ in s)
        u = sum(y == 'U' for _, y, _ in s)
        r = sum(w == 1 and y == 'W' for w, y, _ in s)
        assert 1 <= a+r <= 6
        best[key] = u+max(a, (a+r+m-1)//m)
    return best


def check_all():
    seen = set(), set()
    best = {}, {}
    counts = [0, 0]
    at_five = {}
    for d in range(1, 8):
        for word in words(d, True):
            offer = offers(word)
            modes = (0, 1) if word[-1] == 'z' else (1,)
            for spare in modes:
                counts[spare] += 1
                if offer not in seen[spare]:
                    add(best[spare], offer)
                    seen[spare].add(offer)
        predicted = formula(d)
        for table in best:
            for key in table.keys() | predicted.keys():
                assert table.get(key) == predicted.get(key), (d, key, table.get(key), predicted.get(key))
        if d == 5:
            at_five = predicted
        if d == 7:
            assert len(predicted) == 13_184
            changed = [s for s in predicted if predicted[s] != at_five[s]]
            assert len(changed) == 512
            assert min(bin(k).count('1') for k in changed) == 3
        print('depth', d, 'sets', len(predicted), 'peaks', sorted(Counter(predicted.values()).items()))
    assert counts == [279, 558]
    print('chains', counts, 'unique costs', list(map(len, seen)))


def three_requests():
    keys = [(0, 'V', 0), (1, 'W', 0), (1, 'W', 1)]
    assert [formula(h)[mask(keys)] for h in range(3, 8)] == [3, 3, 2, 2, 1]
    # The inside-to-before conversion preserves every hit, yet changes
    # the menu cost on the original, distinct tagged request indices.
    rows = [request(k) for k in keys]
    converted = [(0, tuple(map(lower, args))) if w else (w, args) for w, args in rows]
    before = [(0, y, a) for _, y, a in keys]
    for (w, (y, z)), key in zip(converted, before):
        assert w == 0 and signature(y, w) == signature(request(key)[1][0], w)
        assert hits(z, w) == bool(key[2])
    for d in range(1, 8):
        for word in words(d, True):
            assert [k in support(word) for k in keys] == [k in support(word) for k in before]
    for pure in (False, True):
        require([Y, o], converted, 3, pure=pure)
        r = require([Y, o], rows, 1, pure=pure)
        # Close a possible spare before quoting, even in the pure control.
        _, node = normal(lam([o], lambda x: replace(r.witness, {b: x})))
        depth = 1
        while node[1]:
            node, = node[1]
            depth += 1
        assert depth == 7
    print('three requests, peak one at depth seven, peak three after conversion')


if __name__ == '__main__':
    check_all()
    three_requests()
