"""A common order of calls chosen before earlier mates are tested, §23.3.

Python 3.9+ without -O. Check the word bound, realize the lists on
separate pairs, then check small typed packed equations. As in (TC1)
each occurrence has its own binder. No enumeration of arbitrary answers.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
import random
import sys

from both_codes import node, recover, source_at, supply, words
from both_series import (P, b, book, controls, cost, depth, encoder,
                         equation_check, g, graft, iterative, jobs, lam, o,
                         order, row, series, src, ty, validate)
import both_three_codes as tc


def bound(t, h):
    """The maximum shortest common length for h orders on t names."""
    k, u = divmod(t, h)
    cost0 = h * (4**t - 4**(t-k))
    if u:
        cost0 += 3*u * 4**(t-k-1)
    assert cost0 == sum(3*4**(t-1-i//h) for i in range(t))
    return cost0


def word(seq):
    w = ()
    for x in reversed(seq):
        w = (w+(x,))*3+w
    return w


def embedding(xs, w):
    j = 0
    for i, y in enumerate(w):
        if j != len(xs) and xs[j] == y:
            yield i
            j += 1
    assert j == len(xs), (xs[:10], w[:10], j, len(xs))


def joining(a, b0, common):
    answer, i, j = [], 0, 0
    for x, y in zip(embedding(common, a), embedding(common, b0)):
        answer.extend(a[i:x])
        answer.extend(b0[j:y])
        assert a[x] == b0[y]
        answer.append(a[x])
        i, j = x+1, y+1
    answer.extend(a[i:])
    answer.extend(b0[j:])
    assert len(answer) == len(a)+len(b0)-len(common)
    return tuple(answer)


def blocks(majors):
    """Merge a forest in decreasing order of savings (OR4)."""
    k = len(majors[0])
    rank = [{v: i for i, v in enumerate(m)} for m in majors]
    sizes = 4**k-1
    shared = {(i, j): set(x) & set(y)
              for i, x in enumerate(majors)
              for j, y in enumerate(majors[:i])}
    edges = [(min(rank[i][x], rank[j][x]), i, j, x)
             for (i, j), names in shared.items() for x in names]
    parts = {i: ([i], word(m)) for i, m in enumerate(majors)}
    roots = list(parts)
    for r, i, j, x in sorted(edges, reverse=True):
        a, c = roots[i], roots[j]
        if a == c:
            continue
        left, ls = parts.pop(a)
        right, rs = parts.pop(c)
        same = (x,)*(3*4**r)
        # Match four positions directly if two low ranks are exchanged.
        if len(shared[i, j]) == 2 and r == 0:
            x1, x2 = sorted(shared[i, j])
            same = (x1, x1, x2, x2)
        parts[a] = (left+right, joining(ls, rs, same))
        for t in right:
            roots[t] = a
    for ids, w in parts.values():
        if len(ids) > 1:
            excess = k*len(ids)-len({x for i in ids for x in majors[i]})
            assert len(w)+len(ids)+excess <= sizes*len(ids)
        yield ids, w


def fit(orders):
    h, t = len(orders), len(orders[0])
    if not t or h == 1:
        return word(orders[0])
    assert all(len(set(s)) == len(s) == t and set(s) == set(orders[0])
               for s in orders)
    k = t//h
    d = 4**(t-k)
    majors = [p[t-k:] for p in orders]
    top = [p[t-k-1] for p in orders]
    others = [word(p[:t-k]) for p in orders]
    absent = set(orders[0])-{v for part in majors for v in part}
    groups = list(blocks(majors))
    singles = sorted(ids[0] for ids, w in groups if len(ids) == 1)
    singles.sort(key=lambda i: top[i])
    unclaimed = sorted(absent - {top[i] for i in singles})
    answer = []
    for r in range(d):
        for ids, w in groups:
            if len(ids) > 1:
                answer.extend(w)
                if r+1 < d:
                    answer.extend(others[i][r] for i in ids)
        for j, i in enumerate(singles):
            x = top[i]
            first = j == 0 or x != top[singles[j-1]]
            last = j+1 == len(singles) or x != top[singles[j+1]]
            if x in absent and first and r % 4 == 3:
                answer.append(x)
            answer.extend(word(majors[i]))
            if x in absent and last and r % 4 == 0:
                answer.append(x)
        if r % 4 == 1:
            answer.extend(sorted(absent-set(unclaimed)))
        if r % 4 == 3:
            answer.extend(unclaimed)
    assert len(answer) <= bound(t, h)
    for p in orders:
        tuple(embedding(word(p), answer))
    return tuple(answer)


def worst(names, h):
    """Choose disjoint terminal parts, then the remaining heavy names."""
    t = len(names)
    k, u = divmod(t, h)
    out = []
    for i in range(h):
        last = names[i*k:i*k+k]
        if i < u:
            last = (names[h*k+i],)+last
        out.append(tuple(x for x in names if x not in last)+last)
    counts = Counter()
    for perm in out:
        counts |= Counter(word(perm))
    w = fit(out)
    assert len(w) == sum(counts.values()) == bound(t, h)
    return tuple(out), w

def length(orders):
    """Independent shortest common supersequence recurrence for tiny tests."""
    texts = tuple(word(s) for s in orders)

    @lru_cache(None)
    def visit(pos):
        cur = [w[i] if i < len(w) else None for w, i in zip(texts, pos)]
        opts = set(cur)-{None}
        if not opts:
            return 0
        return 1 + min(visit(tuple(j+(x == y) for j, y in zip(pos, cur))) for x in opts)
    result = visit((0,)*len(texts))
    visit.cache_clear()
    return result


def combinatorics():
    rng = random.Random(2319)
    total = tiny = 0
    for t in range(1, 5):
        letters = tuple(range(t))
        for h in range(1, 1+(4 if t <= 3 else 2)):
            best = 0
            for perms in combinations_with_replacement(permutations(letters), h):
                w = fit(perms)
                total += 1
                if t <= 2 or (t == 3 and h <= 2):
                    size = length(perms)
                    assert size <= len(w)
                    best = max(best, size)
                    tiny += 1
            if best:
                assert best == bound(t, h)
    for t in range(2, 7):
        for h in range(1, t+3):
            worst(tuple(range(t)), h)
            for _ in range(15):
                fit([tuple(rng.sample(range(t), t)) for _ in range(h)])
    # Two overlapping major sets with interchanged ranks, and larger components.
    examples = [
        [(0, 1, 2, 3), (0, 1, 3, 2)],
        [(0, 1, 2, 3, 4, 5), (1, 2, 4, 5, 0, 3), (2, 3, 4, 5, 1, 0)],
        [(0, 1, 2, 3, 4, 5), (0, 1, 4, 5, 2, 3), (0, 1, 2, 5, 3, 4)],
    ]
    for example in examples:
        fit(example)
    components = 0
    for k in range(2, 6):
        for v in range(2, 7):
            for _ in range(12):
                majors = [tuple(rng.sample(range(2*k), k)) for _ in range(v)]
                checked = []
                for ids, w in blocks(majors):
                    checked.extend(ids)
                    for i in ids:
                        tuple(embedding(word(majors[i]), w))
                assert sorted(checked) == list(range(v))
                components += 1
    print('finite families, independent minima, seeded examples, block tests',
          total, tiny, 15*sum(t+2 for t in range(2, 7)), components)

def options(s, a, r):
    t = s-1-a
    h = max(2 if a == r == 0 else 1, 4**a)
    count = min(max(t, 1), h)
    return count, (count-1).bit_length()


def here(s, a, r):
    return bound(s-1-a, options(s, a, r)[0])


def price(m, s):
    return 3*s + sum(here(s, a, r) for a in range(s) for r in range(3)) + depth(m, 2*s-1)


def bits(s, a, r):
    # A bit is (group, primary field), X first. Read its opposite.
    prev = [(c, i) for c in range(a) for i in range(2)]
    n = options(s, a, r)[1]
    if r:
        return prev[:n]
    return prev[:-1][:max(0, n-1)] + [(a, 0)]


def strings(s, a, r):
    """Fixed current bit right when there are no choices at exit 0."""
    n = options(s, a, r)[1]
    if n == 0:
        return ['' if r else 'r']
    return [format(i, '0'+str(n)+'b').replace('0', 'l').replace('1', 'r')
            for i in range(2**n)]


def routed(s):
    orig, tree, old = tc.plan(s)
    names, roots, orders, copies = [], {}, {}, {}
    for a in range(s):
        for r in range(3):
            count, _ = options(s, a, r)
            perms, w = worst(tuple(range(a+1, s)), count)
            vs = tc.lists(a, s)[:-1]
            for k, string in enumerate(strings(s, a, r)):
                p = orders[a, r, string] = perms[k % count]
                positions = [old[a, r, v] for v in vs]
                tags = tuple(p[orig[j]-a-1] for j in positions)
                assert tags == word(p)
                copies[a, r, string] = dict(zip(
                    positions, (len(names)+j for j in tuple(embedding(tags, w)))))
            names.extend(w)
            roots[a, r, ()] = len(names)
            names.append(a)
    assert len(names)+depth(3, 2*s-1) == price(3, s)
    rr = {old[key]: i for key, i in roots.items()}
    for d in copies.values():
        d.update(rr)

    def cut(t, a, r):
        q, i, k = (old[a, j, ()] for j in range(3))
        assert t[0] == (i, 0)
        assert t[1][0] == (q, 1) and t[2][0] == (k, 1)
        return t[2][1] if r == 2 else t[1][r+1]

    def side(a, r, part):
        def read(prefix=''):
            how = bits(s, a, r)
            if len(prefix) < len(how):
                c, j = how[len(prefix)]
                arms = [read(prefix+d) for d in 'lr']
                return node(roots[c, j+1, ()], 1-j, *arms)
            if (a, r, prefix) not in copies:
                return None
            move = copies[a, r, prefix]

            def insert(v):
                if v is not None:
                    (x, j), l, u = v
                    if r == 0 and x == old[a, 1, ()] and j == 1:
                        assert u is None
                        return insert(l)
                    return node(move[x], j, insert(l), insert(u))
            return insert(part)
        return read()

    def change(a, t):
        if a == s:
            assert t is None
            return None
        q, i, k = (roots[a, j, ()] for j in range(3))
        u, v, w = (side(a, r, cut(t, a, r)) for r in range(3))
        return node(i, 0, node(q, 1, u, v), node(k, 1, w, change(a+1, t[2][2])))
    result = change(0, tree)
    used = set()

    def verify(t, path):
        if t is not None:
            v, l, r = t
            assert v not in path
            used.add(v[0])
            verify(l, path | {v})
            verify(r, path | {v})
    verify(result, set())
    assert used == set(range(len(names)))
    return names, result, roots, copies, orders, old

def rows(s, roots, copies, orders, old):
    rr = {old[key]: i for key, i in roots.items()}
    for key, spec, hit, compare in tc.cases(s, old):
        name, a, p = key[0], key[1], key[2] if len(key) > 2 else None
        if key[0] == 'control' and p in (1, 3, 7):
            yield key, spec, rr[hit], ()
            continue
        if name == 'control':
            r = 1 if p in (2, 4) else 2
        else:
            r = 0 if name == 'boundary' else p
        if not r and name == 'second':
            continue
        for seq in strings(s, a, r):
            if name == 'boundary' and 'l' in seq:
                continue
            prm = orders[a, r, seq]
            move = copies[a, r, seq]
            bits0 = bits(s, a, r)
            assert len(bits0) == len(seq)
            value = dict(zip(bits0, seq))
            out = list(spec)
            for c in range(a):
                out[c] = tuple('+r'+value.get((c, i), 'r') for i in range(2))
            if r == 0:
                if a:
                    y = '!r' if name in ('start', 'boundary') else 'r-'
                    out[a-1] = out[a-1][0], y
                y = '+ll' if name in ('start', 'boundary', 'order') else spec[a][1]
                out[a] = '+l'+value[a, 0], y
            for x, y in enumerate(prm, a+1):
                out[y] = spec[x]
            yield (*key, seq), tuple(out), move[hit], tuple(move[v] for v in compare)

    for key, spec, hit in controls(s, roots, jobs(s)):
        if key[0] == 'switch':
            a = key[1]//2
            spec = (('+rr', '+rr'),)*a+spec[a:]
        yield key, spec, hit, ()


def opened(s):
    names, tree, roots, *data = routed(s)
    tail = node(roots[s-1, 2, ()], 0)
    for v in reversed(jobs(s)):
        j = src(roots, v)
        tail = node(len(names)+v, v % 2, node(j, 1-v % 2), tail)
    return (names+[v//2 for v in jobs(s)], graft(s, tree, roots, tail),
            rows(s, roots, *data))


def check(s, reverse):
    names, tree, todo = opened(s)
    total = flips = steps = longest = 0
    roles = Counter()
    for key, spec, i, compared in todo:
        val, cost0 = source_at(tree, names, spec)
        assert val == i, (s, key, spec, val, i)
        for j in compared:
            assert i < j
            if reverse:
                actual, _ = source_at(tree, names, spec, (i, j))
                assert actual is None, (s, key, i, j, actual)
                flips += 1
        total += 1
        roles[key[0]] += 1
        steps += cost0
        longest = max(longest, cost0)
    print('s, list length, packed minimum, flips, steps, longest',
          s, total, price(3, s), flips, steps, longest)
    print(roles)

def typed(m, s):
    names, tree, roots, *data = routed(s)
    mark = object()
    end = graft(s, tree, roots, mark)
    tasks = jobs(s)

    def packed(tr):
        def term(y, spare):
            def write(fs, v):
                if v is mark:
                    def letter(i):
                        child = fs[src(roots, i)][1-i % 2](spare, spare)
                        return i//2, lambda pair, tail: pair[i % 2](child, tail)
                    z = fs[roots[s-1, 2, ()]][0](spare, spare)
                    return series(m, y, spare, list(map(letter, tasks)), z)
                if v is None:
                    return spare
                (i, j), l, r = v
                return fs[i][j](write(fs, l), write(fs, r))

            def step(fs):
                if len(fs) == len(names):
                    return write(fs, tr)
                code = book(m)[names[len(fs)]]
                return y(lam([P]*m, lambda *ff:
                             recover(m, ff, code, lambda pair: step(fs+(pair,)), spare)))
            return step(())
        return lam([ty(m), o], term)

    ans = packed(end)
    d = price(m, s)
    assert cost(ans) == d and order(ans.ty) == 5
    validate(ans, set())
    us = []
    for key, specs, _, _ in rows(s, roots, *data):
        u = encoder(m, [supply(a) for a in specs])
        validate(u, {b, g})
        assert order(u.ty) == 4
        us.append(u)
        assert iterative(row(ans(u, b), 0), limit=1_000_000), key

    i, q = roots[0, 1, ()], roots[0, 0, ()]
    def swap0(t):
        if t is None or t is mark:
            return t
        (x, j), l, r = t
        return node({i: q, q: i}.get(x, x), j, swap0(l), swap0(r))
    wrong = packed(swap0(end))
    extra = []
    if s >= 3:
        # Force the right-hand order for BOTH values of the first selector.
        (d0, j), l, r = end
        a, sel, rest = l
        pos, first, second = sel
        assert pos == (i, 1) and first and second
        extra = [packed(((d0, j), (a, (pos, second, second), rest), r))]
    print('packed m, s, rows, minimum', m, s, len(us), d)
    equation_check(us, ans, wrong, d, product_limit=36_000_000, extra_controls=extra)


if __name__ == '__main__':
    sys.setrecursionlimit(4500)
    combinatorics()
    assert [price(3, s) for s in range(1, 7)] == [4, 17, 75, 330, 1522, 6853]
    for size in range(1, 7):
        check(size, True)
    for size in (1, 2, 3):
        typed(3, size)
    print('four slots, price and denominator', price(4, 288), 4**288)
    assert price(4, 288) > 4**289
