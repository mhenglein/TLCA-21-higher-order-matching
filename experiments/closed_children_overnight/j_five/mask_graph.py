"""Checks for mask_graph.md. Standard library and the local typed checker."""
from collections import deque
from functools import lru_cache
from itertools import chain, product

from distance import YO, ZO, extremal, maxima, next_rows, shortest, tracks
from replay import I, K, S, arrow, lam, o, order
from rows import C, P, left, read, right
from support import check_row


def bits(xs):
    return sum(1 << j for j in set(xs))


def letters(m):
    while m:
        j = m & -m
        yield j.bit_length()-1
        m ^= j


def subsets(m):
    u = m
    while True:
        yield u
        if u == 0:
            break
        u = (u-1) & m


def visible(words, s):
    return bits(t for t, w in enumerate(words) if bits(w) & s)


def free(words, heads, s):
    return next((op for op in heads if not (op[0] & visible(words, s))), None)


@lru_cache(4096)
def records(words, m):
    # A row meeting no placed letter imposes no demand on the mask.
    for_mask = []
    for active in range(1, 1 << m):
        first = tuple(next((1 << j for j in w if active >> j & 1), 0)
                      for w in words)
        relevant = bits(t for t, f in enumerate(first) if f)
        for un in subsets(active):
            want = bits(t for t, f in enumerate(first) if f & un)
            for_mask.append((relevant, want, visible(words, un), active ^ un, un))
    return tuple(for_mask)


def schedule(words, heads, m, b_roles=1, opposite=1):
    """A plan with the least number of main calls for the given words."""
    assert opposite & b_roles == opposite
    assert all(0 < e < (1 << len(words)) for e, z in heads)
    assert heads
    cheap = {s: free(words, heads, s) for s in range(1 << m)}
    touched = bits(chain(*words))
    rows = [(e, z, x, u) for relevant, want, seen_u, x, u in records(words, m)
            if not (x | u) & ~touched
            for e, z in heads if relevant & e == want and (not z or seen_u & ~e == 0)]
    best = None
    for extra in subsets(b_roles ^ opposite):
        active = opposite | extra
        root = bits(j for j in letters(active) if cheap[1 << j] is None)
        todo = deque([(root, frozenset(), ())])
        seen = set()
        while todo:
            rk, pending, prog = todo.popleft()
            if (rk, pending) in seen:
                continue
            seen.add((rk, pending))
            if best and len(prog) >= len(best[1]):
                break
            if not (rk or pending):
                best = (active, prog)
                break
            for e, z, x, u in rows:
                if u & (b_roles ^ active):
                    continue
                covered = frozenset(s for s in pending if s & ~(x | u) == 0)
                if not (covered or rk & x):
                    continue
                rem = pending - covered
                if not z and cheap[u] is None:
                    rem = rem | {u}
                rec = (e, z, x, u, rk & x, covered)
                todo.append((rk & ~x, rem, prog + (rec,)))
    return best


def size(plan):
    return None if plan is None else len(plan[1])


def check_plan(words, heads, plan, b_roles=1, opposite=1):
    # Verify which call supplies each root and each link.
    active, prog = plan
    assert opposite & active == opposite and active & b_roles == active
    need = {j for j in letters(active) if free(words, heads, 1 << j) is None}
    pending = set()
    for e, z, x, u, roots, old in prog:
        assert (e, z) in heads and not x & u and not u & (b_roles ^ active)
        for t, w in enumerate(words):
            observed = [j for j in w if (x | u) >> j & 1]
            if observed:
                assert (u >> observed[0] & 1) == (e >> t & 1)
            if z and not e >> t & 1:
                assert not set(letters(u)).intersection(w)
        for j in letters(roots):
            assert x >> j & 1
            need.remove(j)
        for s in old:
            assert s & ~(x | u) == 0
            pending.remove(s)
        if not z and free(words, heads, u) is None:
            pending.add(u)
    assert not (pending or need)


# Produce actual terms. Terminal slots have arities n_j, with A using
# direction lhs[j] and B using rhs[j] where that entry is present.
def types(heads, ars):
    fs = [arrow(*([o]*(n+1))) for n in ars]
    return [ZO if z else YO for e, z in heads]+[arrow(*fs, o), o]


def params(words, heads, ars, lhs, rhs, row, b, g, p, trees=None):
    t = row - 2
    null, miss = K(b), K(K(b))

    def op(e, z):
        def apply(c, d=None):
            if row == 0:
                return c(left, I if z else lam([o], lambda l: d(l, b)))
            if row == 1:
                return c(right if z else lam([o, o], lambda l, r: d(b, r)), null)
            if e >> t & 1:
                inner = c(left, I)
                return c(miss, K(inner if z else d(inner, b)))
            if z:
                return c(left, null)
            return c(K(K(c(left, lam([o], lambda l: d(l, b))))), null)
        return lam([C] if z else [C, P], apply)

    def end(*args):
        def run(w, dirs, v):
            for j in reversed(w):
                v = args[j](*(v if i == dirs[j] else b for i in range(ars[j])))
            return v
        if trees is not None:
            def visit(tree, v):
                if isinstance(tree, int):
                    return v if tree else b
                k, *children = tree
                assert len(children) == ars[k]
                return args[k](*(visit(child, v) for child in children))
            if row >= 2:
                return visit(trees[row], p)
            return g(lam([o], lambda v: visit(trees[row], v)))
        if row >= 2:
            return run(words[t], lhs, p)
        ds = lhs if row == 0 else rhs
        return g(lam([o], lambda v: run(tuple(j for j in range(len(ars))
                                            if ds[j] is not None), ds, v)))

    slots = [arrow(*([o]*(n+1))) for n in ars]
    return [op(*h) for h in heads] + [lam(slots, end), b]


def build(words, heads, ars, lhs, rhs, plan, stop=0, answer=None):
    active, prog = plan
    ts = types(heads, ars)

    def term(*params):
        blocks, f, b = {}, params[-2], params[-1]

        def call(e, z, c, d):
            y = params[heads.index((e, z))]
            return y(c) if z else y(c, d)

        def selector(s, start, j=None):
            h = free(words, heads, s)
            if h:
                return lam([o, o], lambda l, r: call(*h, lam([P, S],
                                                     lambda x, u: x(l, r)), right))
            for i in range(start, len(prog)):
                roots, old = prog[i][4:]
                if (j is None and s in old) or (j is not None and roots >> j & 1):
                    return blocks[i][0]
            raise AssertionError((s, start))

        def cell(j):
            def arg(*holes):
                if lhs[j] is None:
                    if rhs[j] is not None and not stop >> j & 1:
                        return holes[rhs[j]]
                    assert answer is not None
                    v = f(*(lam([o]*n, lambda *ss, a=a: ss[a])
                            for n, a in zip(ars, answer)))
                    if rhs[j] is None:
                        return v
                else:
                    v = holes[lhs[j]]
                for i, (e, z, x, u, roots, old) in enumerate(prog):
                    if u >> j & 1:
                        v = blocks[i][1](v)
                    elif x >> j & 1 and not roots >> j & 1:
                        second = (holes[rhs[j]] if rhs[j] is not None
                                  and not active >> j & 1 else b)
                        v = blocks[i][0](v, second)
                if active >> j & 1:
                    v = selector(1 << j, 0, j)(v, holes[rhs[j]])
                return v
            return lam([o]*ars[j], arg)

        def nest(i):
            if i < 0:
                return f(*(cell(j) for j in range(len(ars))))
            e, z, x, u = prog[i][:4]
            d = None if z else selector(u, i+1)

            def cont(xi, ui):
                blocks[i] = xi, ui
                return nest(i-1)
            return call(e, z, lam([P, S], cont), d)
        return nest(len(prog)-1)

    a = lam(ts, term)
    assert a.ty == arrow(*ts, o) and order(a.ty) == 5
    return a


def typed(words, heads, ars, lhs, rhs, plan):
    b = bits(j for j, k in enumerate(rhs) if k is not None)
    d = bits(j for j, k in enumerate(rhs) if k is not None and k != lhs[j])
    check_plan(words, heads, plan, b, d)
    a = build(words, heads, ars, lhs, rhs, plan)
    for i in range(len(words)+2):
        check_row(read(lambda *env: a(*params(words, heads, ars, lhs, rhs, i, *env)),
                       int(i >= 2)), True)
    return len(words)+2


# Terminal trees: 0 means b, 1 means the local goal, (j,...) tests slot j.
def routes(tree, ars):
    def follow(tree, ds):
        if isinstance(tree, int):
            if tree:
                yield ds
            return
        j, *children = tree
        assert len(children) == ars[j]
        for i, child in enumerate(children):
            if ds[j] in (None, i):
                yield from follow(child, ds[:j]+(i,)+ds[j+1:])
    return follow(tree, (None,)*len(ars))


def trace(tree, lhs, rhs, stop):
    w = []
    while not isinstance(tree, int):
        j, *children = tree
        if lhs[j] is not None:
            w.append(j)
            tree = children[lhs[j]]
        elif rhs[j] is None:
            return tuple(w)
        elif stop >> j & 1:
            return tuple(w+[j])
        else:
            tree = children[rhs[j]]
    return tuple(w) if tree else None


def choose(trees, heads, ars):
    # Assumes a separate common answer on the inside rows.
    best = None
    for lhs in routes(trees[0], ars):
        for rhs in routes(trees[1], ars):
            ab = bits(j for j, a in enumerate(lhs) if a is not None and rhs[j] is not None)
            opp = bits(j for j in letters(ab) if lhs[j] != rhs[j])
            other = bits(j for j, a in enumerate(lhs) if a is None and rhs[j] is not None)
            for stop in subsets(other):
                words = tuple(trace(t, lhs, rhs, stop) for t in trees[2:])
                if None in words:
                    continue
                x = schedule(words, heads, len(ars), ab | stop, opp | stop)
                if x and (best is None or size(x) < size(best[0])):
                    check_plan(words, heads, x, ab | stop, opp | stop)
                    best = (x, words, lhs, rhs, stop)
    return best


def check_trees(trees, heads, ars, answer, depth):
    # The supplied answer here uses F on a single tuple of projections.
    assert all(answer in routes_filled(t, ars, answer) for t in trees[2:])
    result = choose(trees, heads, ars)
    if result is None:
        assert depth is None
        return 0
    plan, words, lhs, rhs, stop = result
    assert size(plan) == depth, result
    term = build(words, heads, ars, lhs, rhs, plan, stop, answer)
    for i in range(len(trees)):
        check_row(read(lambda *env: term(*params(words, heads, ars, lhs, rhs, i, *env,
                                              trees=trees)), int(i >= 2)), True)
    return len(trees)


def routes_filled(t, ars, defaults):
    for path in routes(t, ars):
        yield tuple(d if j is None else j for j, d in zip(path, defaults))

# Independently approximate the old-column search of distance.py.
# Only the relations on the globals depend on the list of available masks.


@lru_cache(4096)
def global_queries(r, masks):
    for_all = []
    for s in product(*([range(3)]*2 + [range(4)]*r)):
        a, b, *ts = s
        if a and any(t not in (0, a) for t in ts):
            continue
        if b:
            support = bits(i for i, t in enumerate(ts) if t)
            if all(support & e for e in masks) and any(t not in (0, b) for t in ts):
                continue
        for_all.append(s)
    return for_all


@lru_cache(1024)
def profiles(rows, masks):
    cols = set(zip(*(h for t, h in rows)))
    for q in global_queries(max(t for t, h in rows)-1, masks):
        cols.add(tuple(q[t] for t, h in rows))
    n = len(rows)-2
    q = ((1, 0)+(1,)*n, (0, 1)+(0,)*n, (0, 0)+(2,)*n)
    while True:
        old = q
        q = maxima([*old, *(tuple((0, a, b, 2)[s] for s, a, b in zip(c, x, y))
                            for c in cols for x in old for y in old)])
        if q == old:
            return q


def levels(r, heads, n):
    masks = tuple(sorted(set(e for e, z in heads)))
    stage = {tuple((i, ()) for i in range(r+2))}
    for level in range(n+1):
        seen, fresh = set(), set()
        for rows in stage:
            q = profiles(rows, masks)
            cols = tuple(maxima(o[2:] for o in q if (not need & 1 or o[0])
                                and (not need & 2 or o[1])) for need in range(4))
            seen.add((tuple(i-2 for i, h in rows[2:]), cols))
            if level == n:
                continue
            for e, z in heads:
                if z:
                    fresh.add(tuple((i, h+block) for i, h in rows for block in
                                    (((1, 1),) if i == 0 else ((2, 0),) if i == 1
                                     else ((0, 3), (1, 1)) if e >> (i-2) & 1
                                     else ((1, 0),))))
                else:
                    for v in q:
                        fresh.add(next_rows(rows, e, v))
        yield seen
        stage = fresh


def oracle(words, needs, stages):
    for i, stage in enumerate(stages):
        for ts, ds in stage:
            for vs in product(*(ds[require] for require in needs)):
                if all(next((vs[j][h] for j in words[t] if vs[j][h] != 1), 2)
                       for h, t in enumerate(ts)):
                    return i
    return None


def finite_check():
    n = 0
    for heads, height in ((((1, False),), 2), (((1, True), (2, False)), 2),
                          (((1, False), (2, False)), 2)):
        stages = tuple(levels(2, heads, height))
        for w in product(tracks(2), repeat=2):
            for opp in (1, 3):
                p = schedule(w, heads, 3, opp, opp)
                got = size(p)
                needs = tuple(3 if opp >> j & 1 else 1 for j in range(3))
                want = oracle(w, needs, stages)
                assert want == (got if got is None or got <= height else None), (
                    w, heads, opp, want, got)
                n += 1
    return n

def examples():
    y = ((1, False), (2, False))
    # Free end, with X required on A and B in different directions.
    n = check_trees(((1, (0, 1, 0)), (0, 0, 1), (1, (0, 1, 0)), (0, (2, 1), 0)),
                    y, (2, 1, 1), (0, 0, 0), 1)
    # A does not use X. B needs R, both inside rows must stop at X.
    n += check_trees(((1, 1), (0, 0, 1), (1, (0, 1, 0)), (0, 1, 0)),
                     y, (2, 1), (0, 0), 1)
    # Only the literal B choice works. Both tracks start right at X.
    n += check_trees(((1, 1), (0, 0, 1), (0, 0, 1), (0, 0, 1)),
                     y, (2, 1), (1, 0), 0)
    # Only the left route at A works. The right route forces a b on the last row.
    n += check_trees(((0, (1, 1), (2, 1)), (0, 0, 1), (1, (0, 1, 0)), (0, 1, 0)),
                     y, (2, 1, 1), (0, 0, 0), 1)
    # This one has an inside answer alone, but neither B-only choice works.
    n += check_trees(((1, 1), (0, 0, 1), (0, 1, 0), (0, 1, 0)),
                     y, (2, 1), (0, 0), None)
    return n


def control():
    # Two forbidden conclusions. A missing head can raise the distance
    # and the least length can exceed the number of unary companions.
    w = ((1, 0), (0, 2, 1), (0,))
    ops = ((1, False), (2, False))
    assert shortest(w) == (0, 1)
    c = schedule(w, ops, 3)
    assert size(c) == 2 and schedule(w, ops[:1], 3) is None
    n = typed(w, ops, [2, 1, 1], [0]*3, [1, None, None], c)
    w = ((0, 2, 1), (3, 1, 0), (1, 0, 3), (4, 2, 3, 0, 1), (4, 3, 0, 2, 1))
    ops = tuple((e, False) for e in (25, 10, 22, 5))
    c = schedule(w, ops, 5)
    assert size(c) == 5
    n += typed(w, ops, [2]+[1]*4, [0]*5, [1]+[None]*4, c)
    # Two terminal choices may be implemented by one block.
    w = ((0, 1, 3), (0, 1, 2, 3), (3, 0, 1))
    ops = ((2, True), (6, False), (4, False))
    c = schedule(w, ops, 4, 7, 3)
    assert c[1][0][4] & 3 == 3
    n += typed(w, ops, [2, 3, 1, 1], [0, 2, 0, 0], [1, 0, 0, None], c)
    # A block simultaneously supplies a terminal position and two links.
    w = ((1, 3, 0, 2), (2, 0, 1, 3), (1, 0))
    ops = ((1, False), (2, False), (3, True))
    c = schedule(w, ops, 4, 7, 3)
    assert any(roots and len(old) == 2 for e, z, x, u, roots, old in c[1])
    n += typed(w, ops, [2, 3, 1, 1], [0, 2, 0, 0], [1, 0, 0, None], c)
    # A repeated word with a block acting on every inside input.
    w = ((1, 0, 1), (1, 0), (1, 1, 0))
    ops = ((7, True),)
    c = schedule(w, ops, 2)
    assert size(c) == 1
    n += typed(w, ops, [2, 1], [0, 0], [1, None], c)
    for k in range(1, 7):
        w = extremal(k)
        ops = ((1, False), (2, False))
        c = schedule(w, ops, k+1)
        assert size(c) == k
        n += typed(w, ops, [2]+[1]*k, [0]*(k+1), [1]+[None]*k, c)
    return n


def full_menus():
    n = 0
    for r, k in ((2, 2), (3, 2), (2, 3)):
        heads = tuple((e, False) for e in range(1, (1 << r)-1))
        for w in product(tracks(k), repeat=r):
            p = shortest(w)
            c = schedule(w, heads, k+1)
            assert size(c) == (None if p is None else len(p)-1)
            if c:
                check_plan(w, heads, c)
            n += 1
    return n


def roles():
    # At each of two positions A can require left or skip it.
    # Independently B can require right or skip it. Both inside
    # words use left. A free end has a common answer F L L.
    def tree(w, b=False):
        v = 1
        for j in reversed(w):
            v = (j, 0, v) if b else (j, v, 0)
        return v

    count = 0
    for heads in (((1, False),), ((1, True), (2, False)), ((1, False), (2, False))):
        stages = tuple(levels(2, heads, 1))
        ws = [(), (0,), (1,), (0, 1), (1, 0)]
        for needs in product(range(4), repeat=2):
            a = tree([j for j, req in enumerate(needs) if req & 1])
            b = tree([j for j, req in enumerate(needs) if req & 2], True)
            for words in product(ws, repeat=2):
                t = (a, b) + tuple(map(tree, words))
                found = choose(t, heads, (2, 2))
                length = size(found[0]) if found else None

                earlier = oracle(words, needs, stages)
                assert earlier == (length if length in (0, 1) else None), (
                    t, heads, needs, earlier, length)
                count += 1
    return count


if __name__ == "__main__":
    print("typed tree and mask examples", examples(), control())
    print("comparisons with the full-menu distance", full_menus())
    print("comparisons with bounded column saturation", finite_check())
    print("comparisons with unused arguments on A or B allowed", roles())
