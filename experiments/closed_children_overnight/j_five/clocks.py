"""Bounded examples and graph-query checks for clock.md, Python 3.9+.

Tile ids and relative clock positions start at zero. All example
allocations put the tiles before the clocks. V uses allocation order.
The tests of the extra clock condition stay outside the matching terms.
"""
from itertools import product
from crossing import iterative
from permutations import P
from replay import G, I, K, ROW, S, arrow, lam, normal, o, order


def lengths(tile):
    a, b = tile
    return 2*len(a), 2*len(b), len(a)+len(b)


def seq(start, k):
    return list(range(start, start+k+1))


def word(s):
    return ''.join(x+x for x in s)


def singleton():
    return ([('a', 'aa')], [()], 'aaaaa#', (4, 2, 3, 4, 5),
            [[[0, 4, 5], [(0, 1), 2, 3, 4, 5], [(0, 2), 3, 4, 5]]])


def tied():
    return ([('a', 'aa'), ('ab', 'c'), ('ad', 'b')], [(1, 2), (), ()],
            'aaaaaabdcbdc#', (1, 2, 4, 5, 6, 7, 9, 10, 11, 12, 12, 12),
            [[[0, 1, 2], [0, 1, 2, 4, 6], [0, 1, 2, 4]],
             [[2, 4, 6, 9, 12], [8, 11, 12], [4, 6, 9, 12]],
             [[3, 5, 7, 10, 12], [6, 9, 12], [4, 6, 9, 12]]])


def separate():
    return ([('a', 'ab'), ('bcd', 'd'), ('d', 'cd')], [(1, 2), (), ()],
            'aabbccdd#', tuple(range(1, 9)),
            [[seq(0, 2), seq(0, 4)], [seq(2, 6), seq(6, 2)], [seq(6, 2), seq(4, 4)]])


def positive(tiles):
    full = ''.join(a for a, b in tiles)
    assert full == ''.join(b for a, b in tiles)
    clocks = word(full)+'#'
    offsets = [0]*3
    table = []
    for tile in tiles:
        track = [seq(r, k) for r, k in zip(offsets, lengths(tile))]
        table.append(track)
        offsets = [p[-1] for p in track]
    return (tiles, [(i,) for i in range(1, len(tiles))]+[()], clocks,
            tuple(range(1, len(clocks))), table)


def choices(v):
    return v if isinstance(v, tuple) else (v,)


def direct(model):
    # Independent statement in terms of minima on sets of clocks.
    tiles, nxt, sym, succ, grid = model
    t = len(grid[0])
    if any(len(row) != t for row in grid):
        return False
    if any(not all(i < j < len(sym) for j in choices(out)) for i, out in enumerate(succ)):
        return False
    for i, ((u, v), row) in enumerate(zip(tiles, grid)):
        if not all(i < j < len(tiles) for j in nxt[i]):
            return False
        if i == 0 and len({min(choices(p[0])) for p in row}) != 1:
            return False
        if not nxt[i] and len({min(choices(p[-1])) for p in row}) != 1:
            return False
        for h, (p, k) in enumerate(zip(row, lengths(tiles[i]))):
            if len(p) != k+1:
                return False
            for j, item in enumerate(p):
                vals = choices(item)
                if j < k:
                    if any(sym[c] == '#' or (h < 2 and sym[c] != word((u, v)[h])[j]) for c in vals):
                        return False
                    if min(choices(p[j+1])) != min(b for c in vals for b in choices(succ[c])):
                        return False
                elif nxt[i]:
                    if min(vals) != min(b for d in nxt[i] for b in choices(grid[d][h][0])):
                        return False
                elif any(sym[c] != '#' for c in vals):
                    return False
    return True


def paths(model, d=0):
    tiles, nxt, *_ = model
    for e in nxt[d]:
        for suffix in paths(model, e):
            yield (d,)+suffix
    if not nxt[d]:
        yield d,


def maxima(model):
    data = [(path, tuple(sum(lengths(model[0][i])[h] for i in path)
                         for h in range(3))) for path in paths(model)]
    return tuple(max(t) for t in zip(*(v for p, v in data)))


def inequalities(model):
    # Tests of anchors only. A guard has one or two ports in the
    # outer body. The second kind of route opens a continuation.
    tiles, nxt, sym, succ, grid = model
    kmax = max(len(p) for row in grid for p in row)
    ports = ['s', 'N'] + [(h, j) for h in range(len(grid[0])) for j in range(kmax)]
    dup = [(h, -1) for h in range(len(grid[0])) if any(len(row[h]) == 1 for row in grid)]
    ports += dup
    labels = [('tile', t, i == 0, not nxt[i]) for i, t in enumerate(tiles)]
    labels += [('clock', letter) for letter in sym]
    edges = [[[] for _ in ports] for _ in labels]
    offset = len(tiles)
    for c, out in enumerate(succ):
        for j in choices(out):
            edges[offset+j][0].append(offset+c)
    for i, row in enumerate(grid):
        for j in nxt[i]:
            edges[j][1].append(i)
        for h, p in enumerate(row):
            for j, entry in enumerate(p):
                for target in choices(entry):
                    edges[offset+target][ports.index((h, j))].append(i)
                    if len(p) == 1:
                        edges[offset+target][ports.index((h, -1))].append(i)

    def queries():
        for i, row in enumerate(grid):
            anchor = [(h, 0) for h in range(len(row))]
            end = [(h, len(p)-1) for h, p in enumerate(row)]
            for vec, on in ((anchor, i == 0), (end, not nxt[i])):
                if on:
                    for port in vec[1:]:
                        yield labels[i], (vec[0],), (port,)
            for h, p in enumerate(row):
                for j in range(len(p)-1):
                    yield labels[i], ('s', (h, j)), ((h, j+1),)
                if nxt[i]:
                    e = end[h] if len(p) > 1 else (h, -1)
                    yield labels[i], ((h, 0), 'N'), (e,)
                if len(p) == 1:
                    yield labels[i], ((h, 0),), ((h, -1),)
    specs = []
    for target, x, y in queries():
        for l, r in ((x, y), (y, x)):
            assert l[0] != r[0] and l[-1] != r[-1]
            body = (ports.index(l[0]), ports.index(r[0]))
            progress = {ports.index(q[0]): (ports.index(q[1]),) for q in (l, r) if len(q) > 1}
            marks = {ports.index(l[-1]): '+', ports.index(r[-1]): '-'}
            specs.append((target, body, progress, marks))
    return labels, ports, edges, specs


def signs(graph):
    labels, ports, edges, specs = graph
    for target, body, progress, marks in specs:
        def events(d, i, q):
            if i == d and q in marks:
                yield marks[q]
                return
            if q is None:
                todo = body if labels[i][0] == 'clock' else ()
            else:
                todo = progress.get(q, ())
            for cell in todo:
                for j in edges[i][cell]:
                    yield from events(d, j, cell)
        yield all(next((v for i in range(len(labels)) for v in events(d, i, None)), '-') == '+'
                  for d, t in enumerate(labels) if t == target)


def typed(graph):
    # Specialize the graph.md terms to the example. Absent labels
    # need no occurrences in the displayed witness or in its rows.
    labels, ports, edges, specs = graph
    letters = tuple(dict.fromkeys(labels))
    m = len(ports)
    types = [P]*m+[S]*3
    cb = arrow(*types, o)
    alloc_ty = arrow(*([P]*m), cb, o)
    reader_ty = arrow(S, S, S, o)
    assert (order(cb), order(alloc_ty)) == (3, 4)

    def program(*env):
        def step(slots):
            i = len(slots)
            if i == len(labels):
                def path(q, z):
                    for v in reversed(slots):
                        z = v[m+q](z)
                    return z
                return env[-1](*(lam([o], lambda u: path(q, u)) for q in range(3)))
            def fold(q, u, v):
                for j in reversed(edges[i][q]):
                    u = slots[j][q](u, v)
                return u
            return env[letters.index(labels[i])](
                *(lam([o, o], lambda u, v: fold(q, u, v)) for q in range(m)),
                lam(types, lambda *vs: step(slots+[vs])))
        return step([])
    witness = lam([alloc_ty]*len(letters)+[reader_ty], program)
    assert order(witness.ty) == 5

    def row(b, g):
        def make(label, *vs):
            ps, c = vs[:-1], vs[-1]
            def visit(saved):
                def wire(q, u):
                    if saved is not None and q in marks:
                        return saved if marks[q] == '+' else b
                    if q is None:
                        seq0 = body if label[0] == 'clock' else ()
                    else:
                        seq0 = progress.get(q, ())
                    for p in reversed(seq0):
                        u = ps[p](u, b)
                    return u
                if saved is None:
                    t = I
                    h = lam([o], visit) if label == target else I
                else:
                    t, h = K(b), K(b)
                return c(*(lam([o, o], lambda x, z: wire(p, x)) for p in range(m)),
                         lam([o], lambda x: wire(None, x)), t, h)
            return visit(None)
        def call(x):
            return witness(*(lam([P]*m+[cb], lambda *vs: make(l, *vs)) for l in letters),
                           lam([S]*3, lambda v, t, h: v(t(h(x)))))
        return g(lam([o], call))

    for target, body, progress, marks in specs:
        term = lam([o, G], row)
        ok = normal(term) == normal(ROW)
        assert ok == iterative(term)
        yield ok


def minimum():
    # Five positions would have to be 0..4 along the longest track.
    # Allow all nonempty forward sets on s and all pointer sets
    # with the desired starting anchor, not just singleton edges.
    def subsets(start, end):
        return [tuple(start+j for j in range(end-start) if mask >> j & 1)
                for mask in range(1, 1 << (end-start))]
    trials = 0
    for ss in product(*(subsets(i+1, 5) for i in range(4))):
        def targets(i):
            return {min(b for v in group for b in ss[v])
                    for group in subsets(i, 4) if group[0] == i}
        mov = [targets(i) for i in range(4)]
        if all(i+1 in mov[i] for i in range(4)):
            assert mov == [{i+1} for i in range(4)]
        trials += 1
    return trials


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    models = [singleton(), tied(), separate(),
              positive([('a', 'aa'), ('aa', 'a')]),
              positive([('', 'ab'), ('a', ''), ('b', '')]), positive([('', '')])]
    assert maxima(tied()) == (6, 6, 6)
    assert maxima(separate()) == (8, 8, 7)
    assert tuple(sorted(tied()[3])) == tied()[3]
    assert tuple(sorted(singleton()[3])) != singleton()[3]
    yes = checks = misses = 0
    for i, model in enumerate(models):
        graph = inequalities(model)
        assert direct(model)
        outcomes = list(signs(graph))
        assert outcomes and all(outcomes)
        yes += len(outcomes)
        if i in (0, 5):
            assert list(typed(graph)) == outcomes
            checks += len(outcomes)
    for track in range(3):
        model = singleton()
        model[4][0][track][1] = 1
        graph = inequalities(model)
        outcomes = list(signs(graph))
        assert not direct(model) and not all(outcomes)
        misses += outcomes.count(False)
        if track == 1:
            assert list(typed(graph)) == outcomes
            checks += len(outcomes)
    print(f'PASS {len(models)} models, {yes} comparisons, {misses} failed controls, '
          f'{checks} typed rows in two evaluators, {minimum()} five-position maps')


if __name__ == '__main__':
    main()
