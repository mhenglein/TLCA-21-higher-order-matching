"""Deleting the fifth request in selected groups of §23.3.

Python 3.9+, ../check.py. The free extra block on a left branch can
serve all unguarded groups. Test this directly on typed witnesses.
"""
from collections import Counter
from itertools import permutations, product

from bounded_returns import b
from lists_prepare import check
from prefix_four import NAMES, pair, request, right_orders, source, witness


def allocate(m, tagged):
    """tagged is ordered, with a guarded group last if there is one."""
    d = 3*len(tagged)+max(1, sum(extra for _, extra in tagged))
    assert tagged and (tagged[-1][1] or all(not guard for _, guard in tagged))
    extra = d-1                 # the same h for all off-path calls
    new = 0
    blocks = {}
    for tag, guard in tagged:
        assert tag not in blocks
        blocks[tag] = tuple(range(new, new+3+guard))
        new += 3+guard
    assert d-new == int(not tagged[-1][1])

    rest = None
    for tag, guard in reversed(tagged):
        x, y = pair(m, tag)
        i, j, k, *hs = blocks[tag]

        def at(r, a, left, right):
            t = ((r, a), left, right)
            for v in reversed(tag):
                t = ((r, v), None, t)
            return t

        yi = ((i, y), None, None)
        final = ((i, y), None, rest)
        if guard:
            # The original fourth block on the right path.
            xk = ((k, x), None, None)
            yk = at(k, y, xk, at(hs[0], y, xk, final))
        else:
            # Under V, this h must be *younger* than k to keep y_k = L.
            xh = ((extra, x), None, None)
            detour = at(extra, y, xh, xh)
            yk = at(k, y, detour, final)
        rest = at(i, x, yi, at(j, x, yi, yk))
    return d, rest, blocks


def trial(m, pairs, counts, tag_all=True):
    d, tree, blocks = allocate(m, pairs)
    seq = right_orders(tree, d)
    t = witness(m, d, tree)
    used = set()
    firsts = [w[:m-1] for w in seq]
    for tag, guard in pairs:
        x, y = pair(m, tag)
        assert firsts.count(tag+(x,)) == 2
        assert firsts.count(tag+(y,)) == 1+guard
        i, j, k, *hs = blocks[tag]
        for name in NAMES:
            u = request(m, tag, name)
            expected = guard or name != 'U'
            check(t(u, b), 0, expected)
            counts['hits' if expected else 'omitted guards lost'] += 1
            if tag_all or name == 'V':
                actual = source(m, d, tree, u)
                want = i if name in ('A', 'C', 'W') else k if guard else d-1
                assert actual == (want if expected else None)
                counts['tagged rows'] += 1
                if name == 'V' and not guard:
                    used.add(actual)
    if any(not v for _, v in pairs):
        assert used == {d-1}
        counts['sharing'] += sum(not v for _, v in pairs) > 1
    counts['lists'] += 1
    return d


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    counts = Counter()
    for m in (2, 3):
        tags = tuple(permutations(range(m), m-2))
        for profile in product((-1, 0, 1), repeat=len(tags)):
            groups = tuple((tag, v) for tag, v in zip(tags, profile) if v >= 0)
            for order in permutations(groups):
                if not order or (1 in profile and not order[-1][1]):
                    continue
                d = trial(m, order, counts)
                assert d == 3*len(groups)+max(1, profile.count(1))
    # A longer shared branch with a common initial tag letter in some groups.
    tags = tuple(permutations(range(4), 2))
    for r in (0, 1, 6):
        d = trial(4, [(tag, int(i >= len(tags)-r)) for i, tag in enumerate(tags)],
                  counts, tag_all=False)
        assert d == 36+max(1, r)
        print('12 groups,', r, 'extra requests,', d, 'blocks')
    print(dict(counts))


if __name__ == '__main__':
    main()
