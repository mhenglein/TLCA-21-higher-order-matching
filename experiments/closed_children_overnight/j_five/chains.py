"""Bounded checks for chains.md. Python 3.9+, no Lean or general search.

In arrays of heads, 0 denotes x, m is the last real head and m+1
means a head is still live at the full gap. Letter numbers in the
word tests are 0 for X, 1..n for the T's, n+1 for A.
"""
from itertools import combinations, product
from _powers import a
from replay import G, I, K, S, Term, arrow, lam, normal, o, order


def waits(n, l, r):
    first = tuple(range(n+2))
    return (n >= 1 and tuple(dict.fromkeys(l)) == first == tuple(dict.fromkeys(r))
            and l.count(0) == l.count(n+1) == r.count(1) == 1
            and r.count(0) == 2 and r.index(0, 1) > r.index(n+1)
            and all(l[:l.index(i+1)].count(i) == 1 for i in range(1, n+1)))


def by_cuts(e, b, p):
    """Return cut ends, and a shortest path of forced waits when finite."""
    m = len(e)-1
    assert 1 <= b <= p <= m and all(i <= e[i] <= m+1 for i in range(b, m+1))
    ends = [p]
    senders = []
    while True:
        j = max(range(b, ends[-1]+1), key=lambda i: e[i])
        if e[j] == ends[-1]:
            return (b-1, ends[-1], m), ()
        senders.append(j)
        if e[j] == m+1:
            assert len(senders) >= 2
            return (b-1, *ends[:-1], m), tuple(senders)
        ends.append(e[j])


def by_paths(e, b, p):
    # Reference test. Does any increasing list whose first head is
    # G-active obey the edge condition and end at an F-active head?
    m = len(e)-1
    for n in range(1, m+1):
        for path in combinations(range(b, m+1), n):
            if (path[0] <= p and e[path[-1]] == m+1
                    and all(j <= e[i] for i, j in zip(path, path[1:]))):
                return n-1
    return None


def family(k):
    ls = [0, 1]
    rs = [0, 1]
    for j in range(2, k+1):
        ls.extend((j, j-1))
        rs.extend((j, j))
    return tuple(ls+[k+1, k]), tuple(rs+[k+1, 0, k+1])


def expand(ends, word):
    return tuple(i for j in word for i in range(ends[j-1]+1 if j else 0, ends[j]+1))


def safe(e, b, p, l, r):
    # Read each actual expanded sequence in order. Every partial exit
    # just takes a prefix. A first visit may always stop immediately.
    m = len(e)-1
    assert tuple(dict.fromkeys(l)) == tuple(range(m+1)) == tuple(dict.fromkeys(r))
    passed = -1
    for i in l:
        if i <= passed:
            assert i >= b and e[i] <= passed
        passed = max(passed, i)
    assert r.count(0) == 2 and r.index(0, 1) > r.index(m)
    passed = -1
    for i in r:
        if i <= passed and i <= p:
            assert i < b and passed == m
        passed = max(passed, i)


def cut_tests():
    done = blocked = 0
    for m in range(2, 8):
        for rest in product(*(range(i, m+2) for i in range(1, m+1))):
            e = (m+1,)+rest
            for b, p in ((1, 1), (1, 2), (2, 2)):
                if (p >= m or m+1 in e[b:p+1] or m+1 not in e[p+1:]):
                    continue
                ends, send = by_cuts(e, b, p)
                best = by_paths(e, b, p)
                if send:
                    assert best == len(send)-1
                    assert b <= send[0] <= p and e[send[-1]] == m+1
                    assert all(i < j <= e[i] for i, j in zip(send, send[1:]))
                    left, right = family(best)
                    assert waits(best, left, right)
                    blocked += 1
                else:
                    assert best is None
                    left, right = (0, 1, 1, 2, 1), (0, 1, 2, 2, 0, 2)
                safe(e, b, p, expand(ends, left), expand(ends, right))
                done += 1
    return done, blocked


def fn(n, body):
    def apply(d, *vs):
        z = vs[-1]
        for i in reversed(body):
            z = vs[i](z)
        return z
    return lam([G]+[S]*(n+2)+[o], apply)


def quote(t):
    out = []
    h, args = normal(t)[1]
    while h != 'a':
        assert isinstance(h, str) and h.startswith('letter') and len(args) == 1
        out.append(int(h[6:]))
        h, args = args[0]
    assert not args
    return tuple(out)


def letters(n):
    return tuple(Term(S, 'letter'+str(i)) for i in range(n+2))


def examples():
    done = raised = 0
    dummy = lam([S], lambda _: a)
    for n in range(1, 10):
        l, r = family(n)
        assert waits(n, l, r)
        f, g = fn(n, l), fn(n, r)
        assert order(f.ty) == order(g.ty) == 4
        for k in range(n, 11):
            vs = letters(k)

            def tail(z):
                for op in reversed(vs[n:k+1]):
                    z = op(z)
                return z
            block = lam([o], tail)
            z = lam([f.ty], lambda y: y(dummy, *vs[:n], block, vs[-1], a))
            assert order(z.ty) == 5
            assert waits(k, quote(z(f)), quote(z(g)))
            raised += 1
        # Drop all but a subsequence and test by actual words, in
        # addition to the independent argument for arbitrary witnesses.
        for k in range(1, n):
            for indexes in combinations(range(1, n+1), k):
                keep = [0, *indexes, n+1]
                def drop(w):
                    return tuple(keep.index(i) for i in w if i in keep)
                assert not waits(k, drop(l), drop(r))
                done += 1
    return raised, done


def join(ops):
    def run(z):
        for op in reversed(tuple(ops)):
            z = op(z)
        return z
    return lam([o], run)


def shorten():
    # Supply long literal runs to the two words. A second, redundant
    # site for T_2 or a later T in the seed also tests site deletion.
    dummy = lam([S], lambda _: a)
    count = 0
    for n in (1, 2, 3):
        f, g = (fn(n, word) for word in family(n))
        for sizes in product((1, 2, 4, 7), repeat=n):
            k = sum(sizes)
            ix = 1
            parts = []
            for size in sizes:
                parts.append(tuple(range(ix, ix+size)))
                ix += size
            def read(steps, end):
                return tuple(quote(h(dummy, *steps, end)) for h in (f, g))
            tags = letters(k+1)
            sites = (tags[0], *(join(tags[i] for i in p) for p in parts), tags[k+1])
            tagged = read(sites, tags[k+2](a))
            assert all(tuple(dict.fromkeys(v)) == tuple(range(k+3)) for v in tagged)
            assert waits(k, *read(sites, tags[k](a) if k >= 2 else a))
            kept = tuple(dict.fromkeys(i for p in parts for i in (p[0], p[-1])))
            short = letters(len(kept))
            blocks = [join(short[1+kept.index(i)] for i in p if i in kept) for p in parts]
            assert len(kept) <= 2*n and waits(len(kept), *read((short[0], *blocks, short[-1]), a))
            count += 1
    return count


def splices():
    # A higher-order call takes three unary slots. Supply all combinations
    # of a charged projection, a plain projection and a charged stop.
    # Compare the nested typed operation with a direct word calculation.
    D = arrow(S, S, S, o)
    dummy = lam([S], lambda _: a)
    count = 0
    for n in range(1, 6):
        vs = letters(n+3)
        for shape in product(range(3), repeat=3):
            ops = [I if k == 0 else vs[i] if k == 1 else K(vs[i](a))
                   for i, k in enumerate(shape)]
            supply = lam([D], lambda d: d(*ops))
            assert order(supply.ty) == 4
            for body in family(n):
                guard = fn(n, body)
                # x, T1, T2..Tn, A. The intervening T's are literals.
                def probe(y, z):
                    return y(lam([S, S, S], lambda u, t, w:
                             z(dummy, u, t, *vs[3:n+2], w, vs[n+2](a))))
                observer = lam([supply.ty, guard.ty], probe)
                assert order(observer.ty) == 5
                expected = []
                for i in body:
                    if 2 <= i <= n:
                        expected.append(i+1)
                    else:
                        slot = 2 if i == n+1 else i
                        if shape[slot]:
                            expected.append(slot)
                        if shape[slot] == 2:
                            break
                else:
                    expected.append(n+2)
                assert quote(observer(supply, guard)) == tuple(expected)
                count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    total, blocked = cut_tests()
    larger, deleted = examples()
    print(f'PASS {total} cuts, {blocked} finite distances, {larger} typed chains, '
          f'{deleted} proper subsequences, {shorten()} compressions, {splices()} splices')
