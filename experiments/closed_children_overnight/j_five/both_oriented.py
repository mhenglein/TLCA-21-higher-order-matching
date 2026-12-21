"""Directional controls for (OD1)–(OD4) of §23.3. Python 3.9+.

Check actual terms for the lower bound. Independently stress the upper
construction with finite threshold and binder-order data. The latter
uses the path theorem in the paper, not the lambda term normalizer.
"""
from functools import lru_cache
from itertools import permutations, product

from both_chains import request
from both_five import ask, tree
from bounded_returns import G, I, P, S, b, g, lam, normal, o, order, validate
from lists_prepare import check, replace, row
from prefix_equation import transfer
from prefix_three import source, witness

ROWS = '!l,l- l-,! r+rl,!l r-,! !r,*l- l+lr,!r l!,r- !,-'.split()
FOUR = {1: 2, 2: 5, 3: 1, 4: 3, 6: 3, 12: 0, 5: 6, 10: 7, 21: 4}


def bounded(rows, d):
    count = 0

    def go(filled, active):
        nonlocal count
        count += 1
        wanted, next_rows = None, []
        for u in active:
            reply = ask(d, filled, u)
            if reply is False:
                return None
            if reply is not True:
                next_rows.append(u)
                if wanted is None:
                    wanted = reply
        if wanted is None:
            return {2**len(v) + sum(k << (len(v)-i-1) for i, k in enumerate(v)):
                    2*j + s for v, (j, s) in filled.items()}
        used = {filled[wanted[:j]] for j in range(len(wanted))}
        for pair in product(range(d), range(2)):
            if pair not in used:
                answer = go({**filled, wanted: pair}, next_rows)
                if answer is not None:
                    return answer
        return None

    return go({}, rows), count


def positive(rows, d, codes):
    t = tree(codes, d)
    a = witness(2, d, t)
    validate(a, set())
    assert order(a.ty) == 5
    for u in rows:
        check(a(u, b), 0, True)
    return t, a


def oriented(u, directions):
    """Check all fields in the typed long normal form, including under g."""
    term = lam([o, G], lambda z, h: replace(u, {b: z, g: h}))
    # Quotation numbers b, g and c as 0, 1 and 2. A ground z has no kids.
    def free(node):
        k, kids = node
        return {k}.union(*(free(t) for t in kids))

    def go(t, depth):
        head, kids = t
        if head == 2:
            assert len(kids) == 2
            for field, d in zip(kids, directions):
                assert depth + int(d == 'l') not in free(field)
                go(field, depth+2)
        elif head == 1:
            assert len(kids) == 1
            go(kids[0], depth+1)
        else:
            assert not kids and head < depth
    go(normal(term)[1], 3)


def thresholds(u, ds):
    """Check all four isolated responses and all intervening pin tests."""
    def chain(fs, word, z):
        for c in reversed(word):
            i = 'xy'.index(c)
            z = fs[i](z, b) if ds[i] == 'l' else fs[i](b, z)
        return z

    def response(w):
        t = lam([o, G, o], lambda a, h, z: replace(
            u(lam([P, P], lambda *fs: chain(fs, w, z))), {b: a, g: h}))
        validate(t, set())
        if normal(t) == normal(lam([o, G, o], lambda a, h, z: z)):
            return 'P'
        if normal(t) == normal(lam([o, G, o], lambda a, h, z: h(I))):
            return 'H'
        check(u(lam([P, P], lambda *fs: chain(fs, w, b))), 0, False)
        return 'M'

    def across(v, w):
        dark = replace(u, {g: lam([S], lambda _: b)})
        t = dark(lam([P, P], lambda *fs: chain(
            fs, v, g(lam([o], lambda z: chain(fs, w, z))))))
        validate(t, {b, g})
        return int(normal(row(t, 0)) == normal(row(g(I), 0)))
    return (''.join(response(w) for w in ('x', 'xy', 'y', 'yx')),
            [across(v, w) for v, w in (('', 'x'), ('', 'y'), ('x', 'y'),
                                        ('y', 'x'), ('', 'xy'), ('', 'yx'))])


def example():
    rows = [request(*s.split(',')) for s in ROWS]
    expected = 'MHPM PMHH PPMH PMHH MHPM PPMH PHPM HHMM'.split()
    directions = 'll ll rl rl rl lr lr ll'.split()
    assert len(rows) == len(expected) == len(directions) == 8
    for i, (u, ds) in enumerate(zip(rows, directions), 1):
        oriented(u, ds)
        words, tests = thresholds(u, ds)
        assert words == expected[i-1]
        assert tests == [0, int(i == 5), 0, 0, 0, 0]
    print('32 isolated responses, 48 tests with a nonempty inner word')
    t, a = positive(rows, 4, FOUR)
    out = [source(2, 4, t, u) for u in rows]
    assert out == [1, 2, 0, 0, 1, 2, 3, 1]
    print('four blocks, sources', out)
    transfer(rows, a, 4, lam([rows[0].ty, o], lambda y, z: z))
    bad, count = bounded(rows, 3)
    assert bad is None
    print('no three-block tree, search nodes', count)
    for i in range(len(rows)):
        subset = rows[:i] + rows[i+1:]
        codes, _ = bounded(subset, 3)
        assert codes is not None
        positive(subset, 3, codes)
    print('typed three-block trees after every single deletion')


# P = pass, M = miss, H = hit. Each pair is the response after the
# first slot and after both, in one of the two orders.
PAIRS = ('PP', 'PM', 'PH', 'MM', 'MH', 'HH')
TABLES = tuple(product(PAIRS, repeat=2))


def certificate(events, table):
    """Apply (*) and record precisely the requirements from (O).
    A winner is immediate (0), delayed at x (1) or delayed at y (2).
    None means failure even before checking (T).
    """
    seen = {}
    for i, (n, c) in enumerate(events):
        w = seen[n] = seen.get(n, '') + c
        u = table[int(w[0] == 'y')][len(w)-1]
        if u == 'P':
            continue
        if u == 'H':
            return 0, frozenset()
        # This first miss must resolve at this very block's mate.
        if len(w) != 1 or table[int(c == 'y')][1] != 'H':
            return None
        middle = {}
        for j, t in events[i+1:]:
            if j == n:
                return 1+int(c == 'y'), frozenset(
                    (seen.get(k, ''), r) for k, r in middle.items() if k < n)
            middle[j] = middle.get(j, '') + t
            v = seen.get(j, '') + middle[j]
            if table[int(v[0] == 'y')][len(v)-1] != 'P':
                return None
        return None
    return None


def firsts(path):
    words, done = {}, {}
    for i, (n, c) in enumerate(path):
        w = words[n] = words.get(n, '') + c
        done.setdefault(w, (i, n))
    return done


def short(events, dx, dy, sister_x):
    """The paper's choices. Flags refer to delayed winners in this
    direction pair and, for sister_x, in the other y direction.
    """
    times = firsts(events)
    assert times['x'][0] == 0
    k, i, j, h = range(4)
    out = [(i, 'x')]
    if 'y' not in times and 'xy' not in times:
        return tuple(out)
    if 'xy' in times and ('y' not in times or times['xy'][0] < times['y'][0]):
        out.append((i, 'y'))
        if 'y' in times:
            out.append((j, 'y'))
        if 'yx' in times:
            out.append((j, 'x'))
        return tuple(out)
    s = j if (dx or sister_x) and times['x'][1] < times['y'][1] else k
    out.append((s, 'y'))
    changes = sorted((t, v) for v, (t, _) in times.items() if len(v) == 2)
    for _, v in changes:
        if v == 'xy':
            if s == j and dy and not dx and changes[-1][1] == 'yx':
                out.extend([(h, 'x'), (h, 'y')])
            else:
                out.append((i, 'y'))
        elif s == k and dx and not dy and changes[-1][1] == 'xy':
            out.extend([(h, 'y'), (h, 'x')])
        else:
            out.append((s, 'x'))
    return tuple(out)


@lru_cache(None)
def all_results(path):
    return [certificate(path, t) for t in TABLES]


def check_path(events):
    # Include every extra (T) condition implied by shortening w.
    old = all_results(events)
    y0 = min((i for i, (n, s) in enumerate(events) if s == 'y'), default=None)
    count = 0
    for dx, dy, other in product(range(2), repeat=3):
        if dx and not any(r and r[0] == 1 for r in old):
            continue
        if dy and not any(r and r[0] == 2 for r in old):
            continue
        if other and y0 != 1:
            continue
        after = short(events, dx, dy, other)
        assert len(after) == len(set(after))
        for t, a, z in zip(TABLES, old, all_results(after)):
            if a is None:
                continue
            kind, need = a
            if (kind == 1 and not dx) or (kind == 2 and not dy):
                continue
            have = {(x, y[:k]) for x, y in need for k in range(1, len(y)+1)}
            assert z is not None and z[1] <= have, (t, events, a, after, z)
            count += 1
    return count


def paths():
    # Up to four blocks suffice for this test generator. Delete
    # every block without a first event and retain binder comparisons.
    for d in range(1, 5):
        pairs = tuple(product(range(d), 'xy'))
        for k in range(d, 2*d+1):
            for path in permutations(pairs, k):
                if path[0][1] != 'x':
                    continue
                if len({n for _, n in firsts(path).values()}) == d:
                    yield path


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    example()
    samples = [check_path(p) for p in paths()]
    print('event paths', len(samples), 'preserved tests', sum(samples))
