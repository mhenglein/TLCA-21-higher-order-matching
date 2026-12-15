"""Exact return peaks from sharp.md. Standard library, Python 3.9+."""
from itertools import permutations, product
from random import Random
from collections import Counter
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from one import B, T, H, run


def tracks(h, k):
    return [p + tuple(range(h, k)) for p in permutations(range(h))]


def substitution(k, seq, z):
    for a in reversed(seq):
        z = k[a](z)
    return z


def schedule(pi, j):
    return tuple(T if i in pi[:j] else H if i == pi[j] else B
                 for i in range(len(pi)))


def value(pi, word, end, src=H):
    # R_j on grounded words. At each step supply the result of the last one.
    acc = src
    for j in range(len(pi)):
        args = list(schedule(pi, j))
        args[pi[j]] = acc
        acc = run(word, args, end)
    return acc


def menu(k):
    pi = tuple(range(k))
    asks = [schedule(pi, j) for j in pi]
    tests = positives = omitted = 0
    for n in range(k+1):
        for order0 in permutations(pi, n):
            for end in (B, H):
                tests += 1
                # Also try a word with individual letters and the whole repeated.
                doubled = tuple(x for i in order0 for x in (i, i)) + order0
                yes = value(pi, order0, end) == H
                assert yes == (value(pi, doubled, end) == H)
                if all(run(order0, a, end) == H for a in asks):
                    assert yes
                if k-1 in order0:
                    assert yes == (order0 == pi)
                else:
                    assert yes == bool(end)
                if all(run(order0, a, end) == H for a in asks[:-1]) and end == H:
                    assert yes
                positives += yes
    for j in pi:
        bad = tuple(i for i in pi if i != j)
        assert value(pi, bad, B) == B
        if j < k-1:
            assert value(pi, bad, H) == B
        for marks in product((B, H, T), repeat=k):
            if marks[j] == H or marks.count(H) != 1:
                continue
            if run(pi, marks, B) == H:
                assert run(bad, marks, B) == H
                omitted += 1
        if j < k-1:
            for cont in product((B, T), repeat=k):
                if run(pi, cont, H) == H:
                    assert run(bad, cont, H) == H
                    omitted += 1
    # Sufficiency is one-way. A callback taking its second argument
    # on p passes at the outer test, yet misses T_1.
    assert value(pi, (1,), H) == H and run((1,), asks[0], H) == B
    print('menu k', k, 'words with endpoints', tests,
          'positive', positives, 'omission checks', omitted)


def types(k):
    c = arrow(*([S]*k), o)
    u = arrow(c, o)
    x = arrow(u, c, o)
    assert [order(t) for t in (S, c, u, x, J.ty)] == [2, 3, 4, 5, 4]
    return c, u, x


def supplies(k, p, b, g, pi):
    cty, _, _ = types(k)
    if pi is None:
        d = lam([cty], lambda c: c(*([I]*k)))
        y = lam([S]*k, lambda *fs: g(lam([o], lambda x:
                                           substitution(fs, range(k), x))))
    else:
        def body(c):
            acc = p
            for j in range(k):
                acc = c(*([K(b), K(acc), I][v] for v in schedule(pi, j)))
            return acc
        d = lam([cty], body)
        y = lam([S]*k, lambda *fs: substitution(fs, pi, b))
    return d, y


def trial(ans, k, pi):
    return read(lambda b, g, p: ans(*supplies(k, p, b, g, pi)), int(pi is not None))


def answer(k, extra):
    c, u, x = types(k)
    if not extra:
        return lam([u, c], lambda d, y: d(y))

    def body(d, y):
        def cb(*fs):
            last = lam([o], lambda z: fs[-1](d(lam(
                [S]*k, lambda *ws: substitution(ws, range(k), z)))))
            return y(*fs[:-1], last)
        return d(lam([S]*k, cb))
    ans = lam([u, c], body)
    assert ans.ty == x
    return ans


def check_witness(h, k):
    qs = tracks(h, k)
    count = packs = 0
    for extra in (False, True):
        m = answer(k, extra)
        checks = [trial(m, k, pi) for pi in [None]+qs]
        for r in checks:
            check_row(r, True)
            count += 1
        if h == 3:
            assert normal(pack(checks)) == normal(J)
            packs += 1
    return count, packs


def derivation(h, k):
    # A row records its track (None on q), older f vector, and a source.
    # Hits in the f vector or in the new z are local. Erasing originals
    # replaces their global p or g. Dark y still records the order.
    pics = tracks(h, k)
    count = len(pics)
    identity = pics[0]
    all_i = (T,)*k
    peak = [0, 0]

    def record(rows):
        peak[0] = max(peak[0], sum(mark != 'global' for _, _, mark in rows))
        peak[1] = max(peak[1], len(rows))

    at_y = {(None, all_i, 'global')}
    for pi in pics:
        for j in range(k):
            if pi == identity and j == k-1:
                at_y.add((pi, all_i, 'global'))
            else:
                at_y.add((pi, schedule(pi, j), 'local'))
    record(at_y)
    assert peak == [count*k-1, count*k+1]
    children = [set() for i in range(k)]
    for pi, fs, mark in at_y:
        seq = identity if pi is None else pi
        alive = mark == 'global' and pi is not None
        j = k if pi is None else k-1 if alive else seq.index(fs.index(H))
        dark = tuple(B if z == H else z for z in fs)
        for i in seq[:j]:
            assert dark[i] == T
            children[i].add((pi, dark+(H,), 'local'))
        if j < k:
            i = seq[j]
            assert fs[i] == H or alive and i == k-1
            children[i].add((pi, fs+(B,), mark))

    through = set()
    for i, rows in enumerate(children):
        record(rows)
        assert len(rows) <= 1 + sum(k-pi.index(i) for pi in pics)
        assert len(rows) <= count*k-1
        for pi, data, mark in rows:
            fi, z = data[i], data[-1]
            if fi == H:
                assert mark == 'local'
            else:
                assert fi == T
                if i == k-1:
                    through.add((pi, data, mark))
                else:
                    assert z == H
    assert len(through) == 2
    inner = set()
    for pi, data, mark in through:
        if pi is None:
            assert data[-1] == H and mark == 'local'
            inner.add((pi, data+all_i, 'local'))
        else:
            assert pi == identity and mark == 'global' and data[-1] == B
            for j in range(k):
                inner.add((pi, data+schedule(pi, j), 'local'))
    record(inner)
    for pi, data, mark in inner:
        assert run(identity, data[-k:], data[k]) == H
    assert peak == [count*k-1, count*k+1]
    print('h,k', h, k, 'initial', count+1, 'peaks', peak,
          'Y children', [len(rows) for rows in children])


# Syntactic controls. Open one or two outer blocks. Optionally open
# a block in each F_i. Calls can mix owners and repeat coordinates.
def layout(k, prefix, parts, depth):
    c, u, _ = types(k)

    def body(d, y):
        def build(old):
            if len(old) < depth:
                n = len(old)
                return d(lam([S]*k, lambda *fs: compose(
                    old+[fs], prefix[n], build(old+[fs]))))
            def arg(i):
                piece = parts[i]
                def use(z):
                    if any(a == depth for a, _ in piece):
                        return d(lam([S]*k, lambda *gs: compose(old+[gs], piece, z)))
                    return compose(old, piece, z)
                return lam([o], use)
            return y(*(arg(i) for i in range(k)))

        def compose(env, part, z):
            for a, i in reversed(part):
                z = env[a][i](z)
            return z
        return build([])
    return lam([u, c], body)


def verdict(k, prefix, parts, depth, pi):
    seq = [pair for part in prefix for pair in part]
    for j in pi:
        seq += [(a if a < depth else depth+j, i) for a, i in parts[j]]
    seen = {}
    for a, i in seq:
        d = seen.setdefault(a, {})
        d[i] = True
        if i == k-1:
            return tuple(d) == pi
    return False


def controls():
    k = 4
    qs = tracks(3, k)
    rng = Random(2215)
    counts = Counter()
    for n in range(70):
        dep = 1+n % 2
        pref = [[(rng.randrange(j+1), rng.randrange(k))
                 for _ in range(rng.randrange(3))] for j in range(dep)]
        parts = [[(rng.randrange(dep+1), rng.randrange(k))
                  for _ in range(rng.randrange(8))] for _ in range(k)]
        if n < 12:
            # A correct inner trigger at various places, or an outer one
            # interrupted by such a trigger, including earlier repetitions.
            pref = [[] for _ in range(dep)]
            parts = [[(0, j)]*2 for j in range(k)]
            j = n % k
            parts[j] = [(dep, i) for i in qs[n % 6]]+parts[j]
        if n == 12:
            pref = [[] for _ in range(dep)]
            parts = [[(0, j)]*3 for j in range(k)]
        ans = layout(k, pref, parts, dep)
        check_row(trial(ans, k, None), True)
        counts['before'] += 1
        for pi in qs:
            good = verdict(k, pref, parts, dep, pi)
            check_row(trial(ans, k, pi), good)
            counts['hits' if good else 'misses'] += 1
    print('typed trigger controls', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    for size in (4, 5, 6):
        menu(size)
    for h0, k0 in ((3, 4), (3, 5), (3, 6), (4, 5)):
        derivation(h0, k0)
        print('typed witnesses, packed products', check_witness(h0, k0))
    controls()
