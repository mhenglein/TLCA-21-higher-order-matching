"""Checks of the clock criterion and unbounded-window counterfamily."""
from itertools import product
from clocks import direct, inequalities, lengths, maxima, paths, seq, signs, word


def pick(tiles):
    # Choose at most two tiles. A refusal is checked against the
    # first-letter condition separately in controls().
    for a, b in tiles:
        if a[:1] == b[:1]:
            return [(a, b)]
    for x, y in product(tiles, repeat=2):
        if (not x[1] and x[0][:1] == y[1][:1]) or (not x[0] and x[1][:1] == y[0][:1]):
            return [x, y]
    return []


def make(tiles):
    nxt = [(1,), ()] if len(tiles) == 2 else [()]
    upper = word(''.join(t[0] for t in tiles))
    lower = word(''.join(t[1] for t in tiles))
    if not upper:
        assert not lower and len(tiles) == 1
        return (tiles, nxt, '#', (), [[[0], [0], [0]]])
    tracks = (upper, lower, upper[0]*((len(upper)+len(lower))//2))
    # Name positions provisionally. Sort with copies just after c.
    c, z = (-1, 0), (3, 0)
    labels = {c: upper[0], z: '#'}
    arcs = {}
    points = []
    for h, text in enumerate(tracks):
        p = [c]+[(h, j) for j in range(1, len(text))]+[z]
        points.append(p)
        for j in range(1, len(text)):
            labels[p[j]] = text[j]
            arcs[p[j]] = p[j+1]
    arcs[c] = max(path[1] for path in points)
    starts = []
    for h, path in enumerate(points):
        if path[1] == arcs[c]:
            starts.append([c])
        else:
            cp = (-1, h+1)
            labels[cp], arcs[cp] = labels[c], path[1]
            starts.append([c, cp])

    keys = sorted(labels)
    assert len(keys) <= 1+sum(map(len, tracks))
    sym = ''.join(labels[v] for v in keys)
    succ = tuple(keys.index(arcs[v]) for v in keys[:-1])
    grid = []
    off = [0, 0, 0]
    for tile in tiles:
        row = []
        for h, k in enumerate(lengths(tile)):
            pos = off[h]
            p = [keys.index(pt) for pt in points[h][pos:pos+k+1]]
            if not pos and k:
                p[0] = tuple(keys.index(pt) for pt in starts[h])
            off[h] += k
            row.append(p)
        grid.append(row)
    return tiles, nxt, sym, succ, grid


def controls():
    words = ('', 'a', 'b', 'ab')
    yes = no = two = count = 0
    for a, b, c, d in product(words, repeat=4):
        tiles = [(a, b), (c, d)]
        expected = any((not u and not v) or (u and v and u[0] == v[0])
                       or (u and not v and any(t[1].startswith(u[0]) for t in tiles))
                       or (v and not u and any(t[0].startswith(v[0]) for t in tiles))
                       for u, v in tiles)
        p = pick(tiles)
        assert bool(p) == expected
        if not p:
            no += 1
            continue
        m = make(p)
        assert direct(m)
        checked = list(signs(inequalities(m)))
        assert checked and all(checked)
        count += len(checked)
        two += len(p) == 2
        yes += 1
    return yes, no, two, count


def counter(n):
    S, T, Q, R = ('c', 'ca'), ('ab', 'ba'), ('ax', 'y'), ('az', 'x')
    tiles = [S]+[T]*n+[Q]+[T]*n+[R]
    nxt = [(1, n+2)]
    for _ in range(2):
        for _ in range(n):
            nxt.append((len(nxt)+1,))
        nxt.append(())
    stem = word('c'+'ab'*n+'a')
    M = len(stem)+2
    assert M == 4*n+6
    # Offsets are shared by the two paths. Columns use x,z,y order.
    keys = [(r, v) for r in range(M) for v, m in zip('xzy', (0, 2, 4)) if r >= m]
    keys.append((M, '#'))
    ix = {v: j for j, v in enumerate(keys)}
    sym = ''.join(stem[r] if r < len(stem) else v for r, v in keys)
    succ = tuple(ix[(r+1, v if r+1 < M else '#')] for r, v in keys[:-1])
    assert list(succ) == sorted(succ)
    assert all(i < j for i, j in zip(succ[:-3], succ[1:]))
    off = lengths(S)
    grid = [[[ix[(r, 'x')] for r in seq(0, k)] for k in off]]
    for track_types, last in (('xyx', Q), ('zxx', R)):
        start = list(off)
        for t in [T]*n+[last]:
            row = []
            for h, k in enumerate(lengths(t)):
                row.append([ix[(r, track_types[h] if r < M else '#')]
                            for r in seq(start[h], k)])
                start[h] += k
            grid.append(row)
        assert start == [M]*3
    return tiles, nxt, sym, succ, grid


def windows(model, bound):
    # Reconstruct traces from all tile paths, without using layer numbers.
    tiles, nxt, sym, succ, grid = model
    shortest = len(sym)
    seen = 0
    for d in range(len(tiles)):
        ps = list(paths(model, d))
        assert len({tuple(tiles[v] for v in p[:bound]) for p in ps}) == 1
        for h in range(3):
            for j, start in enumerate(grid[d][h]):
                run = [start]
                while sym[run[-1]] != '#':
                    run.append(succ[run[-1]])
                lists = []
                for p in ps:
                    taken = [c for t in p for c in grid[t][h][:-1]]
                    taken.append(grid[p[-1]][h][-1])
                    assert len(taken[j:]) == len(run)
                    lists.append(taken[j:])
                assert run == [min(a) for a in zip(*lists)]
                for q, target in enumerate(run):
                    seen += 1
                    if any(sym[vs[q]] != sym[target] for vs in lists):
                        shortest = min(shortest, q)
                        assert q > bound
    return seen, shortest


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    yes, no, two, comparisons = controls()
    total = graph = 0
    for n in (1, 2, 3, 6, 12):
        model = counter(n)
        assert direct(model)
        tests = list(signs(inequalities(model)))
        assert all(tests)
        graph += len(tests)
        assert maxima(model) == (4*n+6,)*3
        checked, shortest = windows(model, n-1)
        assert shortest == 4*n
        total += checked
    print(f'PASS {yes} models ({two} pairs), {no} criterion misses, {comparisons} comparisons, '
          f'{graph} family queries, {total} displacement checks')


if __name__ == '__main__':
    main()
