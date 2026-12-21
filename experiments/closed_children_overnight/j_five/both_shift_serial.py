"""Sharpness controls for the serial counts (MS6), (OC2), Python 3.9+.

Use the typed term normalizer to obtain all replies. Check the partition
on every suffix by every first probe, including nonminimal probes.
"""
from both_projection import PROJ
from both_serial import all_probes, alternating, available, expand, histories, observe, printed
from bounded_returns import P, arrow, b, lam, o, order, validate
from uniform import const


def varied(m, rank, t):
    def body(c):
        def read(tree, v, h):
            asked = {tree[v[:j]]: PROJ[int(d)] for j, d in enumerate(v)}
            for i, s in enumerate(available(m, tree, v)):
                k = h+(i,)
                # In a special reply all further slot tests stop.
                if (h and rank[h] == t) or rank[k] > t:
                    asked[s] = const(b)
                    continue
                a, choices = expand(tree, v, s)
                target = choices[0]
                if rank[k] == t:
                    # Take any *other* open position, even deeper.
                    opened = {w+d for w in a for d in '01'} - a.keys()
                    target = min(opened - {target})
                asked[s] = const(read(a, target, k))
            return c(*(asked[i] for i in range(m)))
        return read({}, '', ())

    u = lam([arrow(*([P] * m), o)], body)
    validate(u, {b})
    assert order(u.ty) == 4
    return u


def inside(m):
    words = histories(m)
    rank = {h: i for i, h in enumerate(words)}
    probes = list(all_probes(list(range(m))))
    fixed = {w: 0 for w in words}
    rows = []
    for t in range(len(words)+1):
        u = varied(m, rank, t)
        row = tuple(observe(m, u, probe) for probe in probes)
        assert 'a' not in row
        rows.append(row)
    assert 'b' not in rows[-1] and len(set(rows)) == len(rows)

    def split(t, j):
        replies = [row[j] for row in rows[t:]]
        if 'b' in replies or len(set(replies)) == 1:
            return False
        assert replies[0] != replies[-1] and len(set(replies[1:])) == 1
        return True

    count = 0
    for i, h in enumerate(words):
        desired, _ = printed(m, h, fixed)
        assert split(i, probes.index(desired))
        count += sum(split(i, j) for j in range(len(probes)))
    assert count == {1: 1, 2: 6, 3: 159}[m]
    print('slots, rows, typed replies, useful first probes across suffixes',
          m, len(rows), len(rows)*len(probes), count)


if __name__ == '__main__':
    for m in (1, 2, 3):
        inside(m)
        alternating(m)
