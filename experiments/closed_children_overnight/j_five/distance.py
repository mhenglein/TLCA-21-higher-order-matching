"""Distance at order five. Run from this folder with Python 3.9 or later."""
from collections import deque
from functools import lru_cache
from itertools import permutations, product

from replay import I, K, S, arrow, lam, o, order
from rows import C, P, left, read, right
from support import check_row, exact

ZO, YO = arrow(C, o), arrow(C, P, o)


def pos(word, i):
    return word.index(i) if i in word else len(word)


def shortest(words):
    # Breadth first search from the binary argument numbered zero.
    assert words and all(0 in w for w in words)
    seen, todo = {0}, deque([(0,)])
    while todo:
        p = todo.popleft()
        i = p[-1]
        if any(i not in w for w in words):
            return p
        for w in words:
            for j in w[:w.index(i)]:
                if j not in seen:
                    seen.add(j)
                    todo.append(p + (j,))


def schedule(words, p):
    masks = []
    for i, j in zip(p, p[1:]):
        mask = sum(1 << t for t, w in enumerate(words)
                   if pos(w, j) < pos(w, i))
        assert 0 < mask < (1 << len(words))-1
        masks.append(mask)
    end = next(1 << t for t, w in enumerate(words) if p[-1] not in w)
    return masks, end


def params(k, r):
    return [ZO] + [YO]*((1 << r)-2) + [arrow(P, *([S]*k), o), o]


def assignment(k, words, row, b, g, pin):
    z, m, t = K(b), K(K(b)), row - 2

    def root(c):
        return (c(left, I), c(right, z), c(m, K(c(left, I))), c(left, z))[
            min(3, row)]

    def app(mask):
        def head(c, d):
            a = lam([o], lambda x: d(x, b))
            if row == 0:
                return c(left, a)
            if row == 1:
                return c(lam([o, o], lambda x, y: d(b, y)), z)
            if mask & (1 << t):
                return c(m, K(d(c(left, I), b)))
            return c(K(K(c(left, a))), z)
        return lam([C, P], head)

    def end(x, *hs):
        def run(value, word):
            for i in reversed(word):
                value = x(value, b) if i == 0 else hs[i-1](value)
            return value
        if row == 0:
            return g(lam([o], lambda v: run(v, tuple(range(1, k+1)) + (0,))))
        if row == 1:
            return g(lam([o], lambda v: x(b, v)))
        return run(pin, words[t])

    return [lam([C], root), *[app(j) for j in range(1, (1 << len(words))-1)],
            lam([P]+[S]*k, end), b]


def body(k, words, p, forbidden=(), base=None, erase=None):
    types = params(k, len(words))
    masks, end = schedule(words, p)
    if base is not None:
        end = base

    def put(*args):
        es, finish = args[:-2], args[-2]

        def connector(l, r):
            return es[end](lam([P, S], lambda x, u: x(l, r)), right)

        def loop(j, d, hs):
            if not j:
                return finish(d, *(hs.get(i, I) for i in range(1, k+1)))

            def cont(x, u):
                return loop(j-1, x, {**hs, p[j]: I if j in forbidden else u})
            return es[masks[j-1]](lam([P, S], cont), d if j != erase else right)

        return loop(len(masks), lam([o, o], connector), {})

    term = lam(types, put)
    assert order(term.ty) == 5 and term.ty == arrow(*types, o)
    return term


def check_body(k, words, p, expected=True, **kwargs):
    term = body(k, words, p, **kwargs)
    results = []
    for i in range(len(words)+2):
        row = read(lambda *a: term(*assignment(k, words, i, *a)), int(i >= 2))
        result = exact(row)
        check_row(row, result)
        results.append(result)
    assert all(results) == expected, (words, p, kwargs, results)
    return len(results)


def extremal(k):
    # The only forward edges away from 0 on these tracks are adjacent.
    paths = []
    for parity in (1, 0):
        w = list(range(k+1))
        for j in range(1, k+1):
            if j % 2 == parity:
                w[j-1], w[j] = w[j], w[j-1]
        if k % 2 != parity:
            w.remove(k)
        paths.append(tuple(w))
    return tuple(paths)


def typed():
    count = 0
    for k in range(1, 8):
        words = extremal(k)
        p = shortest(words)
        assert p == tuple(range(k+1))
        count += check_body(k, words, p)
        for j in range(1, k+1):
            count += check_body(k, words, p, False, forbidden=(j,))
            count += check_body(k, words, p, False, erase=j)
        count += check_body(k, words, p, False,
                            base=1 if k % 2 else 2)
    for words in (((1, 0), (1, 0, 2), (0, 2, 1)),
                  ((0, 3, 1), (1, 0, 2), (1, 0, 3)),
                  ((1, 0, 0, 2), (0, 0, 1, 1, 3), (0, 1, 2, 2), (2, 1, 0)),
                  ((0, 2, 1, 1), (1, 0, 2), (0, 1, 1, 3, 2))):
        k = max(map(max, words))
        p = shortest(words)
        assert p
        count += check_body(k, words, p)
        for j in range(1, len(p)):
            count += check_body(k, words, p, False, forbidden=(j,))
    return count


# A second calculation. Overestimate the power of global queries using
# only two relations, then saturate projections and constants at a cut.
# Query symbols 0,1,2,3 = bottom, left, right, constant hit.
# Row results 0,1,2 = miss, required projection, constant hit.
def compatible(s):
    a, b, *ts = s
    if a and any(t not in (0, a) for t in ts):
        return False
    return not (b and all(ts)) or set(ts) == {b}


def maxima(vs):
    keep = []
    for x in sorted(set(vs), key=sum, reverse=True):
        if not any(all(a <= b for a, b in zip(x, y)) for y in keep):
            keep.append(x)
    return tuple(sorted(keep))


@lru_cache(None)
def profiles(rows):
    # Row = (color, tuple of old columns). A and B come first.
    r = max(t for t, _ in rows) - 1
    cols = set(zip(*(h for t, h in rows)))
    for s in product(*([range(3)]*2 + [range(4)]*r)):
        if compatible(s):
            cols.add(tuple(s[t] for t, h in rows))
    left_hole = (1, 0)+(1,)*(len(rows)-2)
    right_hole = (0, 1)+(0,)*(len(rows)-2)
    q = (left_hole, right_hole, (0, 0)+(2,)*(len(rows)-2))
    while True:
        old = q
        q = maxima([*old, *(tuple((0, a, b, 2)[s] for s, a, b in zip(c, x, y))
                            for c in cols for x in old for y in old)])
        if q == old:
            return q


def next_rows(rows, mask, d):
    # Every listed argument test must pass. Duplicates can be identified.
    out = set()
    for (i, h), val in zip(rows, d):
        if i == 0:
            blocks = ((1, val),)
        elif i == 1:
            blocks = ((2*val, 0),)
        else:
            assert val in range(3)
            blocks = ((1, (0, 1, 3)[val]), (0, 3) if mask & (1 << (i-2))
                      else (3, 0))
        for block in blocks:
            out.add((i, h + block))
    return tuple(sorted(out))


def contexts(r, depth):
    # Number the colors A,B,0,... starting at 0. Add Z explicitly
    # at the end of each pass. It uses the first inside color as E.
    level = {tuple((i, ()) for i in range(r+2))}
    yield level
    for _ in range(depth):
        fresh = set()
        for rows in level:
            for mask in range(1, (1 << r)-1):
                for d in profiles(rows):
                    fresh.add(next_rows(rows, mask, d))
            fresh.add(tuple((i, h+block) for i, h in rows for block in
                            (((1, 1),) if i == 0 else ((2, 0),) if i == 1
                             else ((0, 3), (1, 1)) if i == 2 else ((1, 0),))))
        level = fresh
        yield level


def finale(rows):
    q = profiles(rows)
    x = maxima(a[2:] for a in q if a[:2] == (1, 1))
    h = maxima(a[2:] for a in q if a[0])
    return tuple(i-2 for i, w in rows[2:]), x, h


def possible(words, signatures):
    k = max(map(max, words))
    for colors, xs, hs in signatures:
        for values in product(xs, *([hs]*k)):
            if all(next((values[i][j] for i in words[t] if values[i][j] != 1), 2)
                   for j, t in enumerate(colors)):
                return True
    return False


def tracks(k):
    for n in range(1, k+2):
        for w in permutations(range(k+1), n):
            if 0 in w:
                yield w


def oracle(r, k, depth):
    sigs = [set(map(finale, group)) for group in contexts(r, depth)]
    counts = [0]*(depth+2)
    for words in product(tracks(k), repeat=r):
        p = shortest(words)
        graph = min(len(p)-1, depth+1) if p else depth+1
        hits = next((i for i, s in enumerate(sigs) if possible(words, s)), depth+1)
        assert graph == hits, (words, graph, hits)
        counts[hits] += 1
    return counts


def tests():
    from rows import at, tables
    inside, _ = tables()
    n = 0
    for table in inside:
        def c(x, u):
            return int(bool(table & at(x, u)))
        for a in range(3):  # D,H,I at a_d
            inner = c(2, a)
            e = c(0, c(2, 2) if a == 2 else a)
            g = c(inner, 0)
            assert e == (c(0, 1) and inner)
            assert g == (c(1, 0) and inner)
            if not a:
                assert not g or inner
                assert not inner or g
                assert not e or c(0, 0)
            n += 1
    return n


def single_source():
    """Check the upper-bound prescriptions against all inside alternatives."""
    from rows import at, tables
    inside, _ = tables()

    def hit(tab, x, u):
        return bool(tab & at(x, u))

    def wins(tab, d, e):
        a = 0 if d == 3 else d
        return hit(tab, 0 if e else 1, 1 if e else 0) and hit(tab, 2, a)

    def choose(tab, d, e):
        # One pair per c test. Link tests on ground holes are separate.
        if hit(tab, 0, 0):
            return ((0, 0),), None
        if not e and hit(tab, 2, 0):
            return ((2, 0),), None
        assert d in (1, 2)
        stop = (0, 1) if e else (1, 0)
        if d == 1:
            return ((stop,) if e else (stop, (2, 1))), (0, 0)
        return (stop, (2, 2)), (1, 0)

    selected, implications = 0, 0
    for tab, d, e in product(inside, range(4), range(2)):
        if not wins(tab, d, e):
            continue
        cs, link = choose(tab, d, e)
        assert len(cs) <= 2
        assert sum(1 not in c for c in cs) + (link == (0, 0)) <= 1
        for x, u in cs:
            assert hit(tab, x, u)
            if 1 in (x, u):
                assert not hit(tab, 0 if x == 1 else x, 0 if u == 1 else u)
        if link == (1, 0):
            assert d == 2
        if link == (0, 0):
            assert d == 1
        selected += 1
        for q, w in product(inside, range(4)):
            if link is not None and not (0, 1, *link)[w]:
                continue
            if all(hit(q, *c) for c in cs):
                assert wins(q, w, e)
                implications += 1
    return selected, implications


if __name__ == "__main__":
    print("positive moves and implications", single_source())
    print("Y identities on inside tables", tests())
    print("typed rows, including negative controls", typed())
    for args in ((2, 2, 2), (3, 1, 1), (2, 3, 1)):
        print("tracks, unaries, depth", args,
              "first positive depth then remaining", oracle(*args))
