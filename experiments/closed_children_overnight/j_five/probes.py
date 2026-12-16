"""Checks for probes.md. Python 3.9+, standard library and local scripts."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

from one import B, H, T, run
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import (C, N, PAIRS, Y, at, check_row, configs, read,
                  right, subset, tables)
from transmission import host, part, unary


def apply(op, x):
    return x if op == T else op


def unary_code(f):
    return {(B, B): B, (B, H): T, (H, H): H}[f(B), f(H)]


def words(k):
    return [(w, end) for j in range(k+1)
            for w in permutations(range(k), j) for end in (B, H)]


def abstract_checks(k):
    # A strengthening for the check only. Allow every monotone table F
    # on the inside callbacks, without requiring it to have a term.
    cs = words(k)
    values = {c: tuple(run(c[0], v, c[1]) for v in product((B, H, T), repeat=k))
              for c in cs}
    assert len(set(values.values())) == len(cs)
    le = [(i,j) for i,c in enumerate(cs) for j,d in enumerate(cs) if i != j
          and all(x <= y for x,y in zip(values[c], values[d]))]
    stats = Counter()
    for bits in product((B, H), repeat=len(cs)):
        if any(bits[i] > bits[j] for i,j in le):
            continue
        stats['monotone'] += 1
        f = dict(zip(cs, bits))
        def probe(w):
            return unary_code(lambda z: f[w,z])
        p0 = probe(())
        ps = [probe((i,)) for i in range(k)]
        good = True
        for (w,end), hit in f.items():
            stats['comparisons'] += 1
            if hit and not apply(p0, run(w, ps, end)):
                good = False
                stats['lost'] += 1
                assert k == 2 and len(w) == 2
        stats['passing'] += good
    assert (stats['lost'] == 0) == (k <= 1)
    print(k, 'new slots', dict(stats))


def hitting(quiet, extra):
    active = [i for i,x in enumerate(quiet) if x >= 2]
    masks = [set(i for i in active if e[i] and e[i] != quiet[i]) for e in extra]
    if any(not m for m in masks):
        return None
    for j in range(len(active)+1):
        for s in combinations(active, j):
            if all(m.intersection(s) for m in masks):
                return len(active)-j
    raise AssertionError


def menu():
    # One callback with binary and unary parameters. Keep ALL positive
    # shifted tests here, and filter by the full list of negative tables.
    _, before = tables()
    quiet = [p for p in PAIRS if 1 not in p]
    for name, _, accepts in list(configs())[:2]:
        fails = [x for x in before if not accepts(x)]
        groups = defaultdict(list)
        for x in before:
            if accepts(x):
                groups[x >> N].append(x)
        stats = Counter()
        for shift, group in groups.items():
            assert all(not shift & at(*p) for p in quiet)
            common = []
            for p in quiet:
                if not all(x & at(*p) for x in group):
                    continue
                proj = at(*p)
                if all(not subset(proj, x) for x in fails):
                    common.append('alone')
                    continue
                if any(subset(proj | (shift << N), x) for x in fails):
                    continue
                extra = [z for z in PAIRS if shift & at(*z)]
                left_over = hitting(p, extra)
                assert left_over is not None and left_over <= 1
                common.append('remaining ' + str(left_over))
            assert common
            stats[common[0]] += len(group)
        print(name, sum(stats.values()), 'positive tables in', len(groups),
              'shift groups, common moves', dict(stats))
    assert hitting((2,2,0), [(1,2,0), (2,3,0)]) == 0
    assert hitting((2,2,0), [(2,0,1)]) is None
    assert hitting((2,2), []) == 2  # no extra test ON THIS CHILD


def supply(mode, b):
    if mode == 'prefix':
        return lam([C], lambda c: c(right, I))
    if mode == 'gone':
        return lam([C], lambda c: b)
    return host(mode, b, b)


def reduced(y, w, b, c):
    def probe(first):
        return lam([o], lambda z: part(
            y, w, b, lam([S], lambda v: v(z) if first else z)))
    return probe(False)(c(probe(True)))


def typed():
    modes = ('relay', 'dead', 'different', 'prefix', 'gone')
    stats = Counter()
    for mode, u, n, ep in product(modes, (T,H,B), range(5), (B,H)):
        def row(probes):
            def body(b, g, p):
                def callback(v):
                    r = p if ep else b
                    for _ in range(n):
                        r = v(r)
                    return r
                fn = reduced if probes else part
                return fn(supply(mode, b), unary(u,b,p), b, lam([S], callback))
            return read(body, 1)
        val = {'relay': run([0]*n, [u], ep), 'dead': ep if not n else B,
               'different': ep, 'prefix': apply(u, B), 'gone': B}[mode]
        for use in (False, True):
            check_row(row(use), val == H)
            stats['inside'] += 1
        if u == B and n and ep == H and mode == 'different':
            # Copying the word at d would return b here.
            assert val == H and run([0]*n, [u], ep) == B
            stats['word fails'] += 1
        if not n and not ep and u == H and mode == 'prefix':
            assert val == H  # P0 matters even if c ignores its argument
            stats['needs outer probe'] += 1
    print('typed', dict(stats))


def common():
    # Different live end supplies give the identical erasure, but only
    # two of them transmit under g. Replacing w by a miss loses those.
    def witness(probes):
        fn = reduced if probes else part
        def term(y, end, w, b):
            return fn(y, w, b, lam([S], lambda v: end(v)))
        return lam([Y, G, S, o], term)
    cases = 0
    rows = []
    assert [order(t) for t in [Y,G,witness(True).ty,J.ty]] == [4,3,5,4]
    def end(i, b, g):
        def inside(v, z):
            return [v(z), v(v(z)), b][i]
        return lam([S], lambda v: g(lam([o], lambda z: inside(v,z))))
    erased = [lam([o], lambda b: end(i, b, lam([S], lambda v: b))) for i in range(3)]
    assert all(normal(t) == normal(erased[0]) for t in erased)
    for i, probes, old in product(range(3), (False, True), (T,B)):
        stmt = witness(probes)
        def body(b, g, p):
            return stmt(supply('relay', b), end(i, b, g), unary(old,b,b), b)
        row = read(body, 0)
        # P0/P1 have to be applied with their actual older assignments.
        check_row(row, i < 2 and old == T)
        if i < 2 and old == T:
            rows.append(row)
        cases += 1
    assert normal(pack(rows)) == normal(J)
    print(cases, 'common erasure before cases and one packed product')


def two():
    cty = arrow(S,S,o)
    yty = arrow(S,cty,o)
    ty = arrow(yty, cty, S, o)
    assert [order(t) for t in [cty,yty,ty]] == [3,4,5]

    def witness(probes):
        def term(y, c, w):
            if not probes:
                return y(w, c)
            def one(i):
                return lam([o], lambda z: y(w, lam(
                    [S,S], lambda u,v: [z,u(z),v(z)][i])))
            return one(0)(c(one(1),one(2)))
        return lam([yty,cty,S], term)

    def host2(mode, b):
        def fn(w,c):
            if mode == 'before':
                return c(w,I)
            return c(lam([o], lambda x: c(I,K(w(b)))), K(b))
        return lam([S,cty], fn)

    seen = Counter()
    for w,ep in words(2):
        def call(u, v, z):
            for j in reversed(w):
                z = (u,v)[j](z)
            return z
        for probes, old in product((False,True), (T,H,B)):
            def body(b,g,p):
                c = lam([S,S], lambda u,v: call(u, v, p if ep else b))
                return witness(probes)(host2('inside', b), c, unary(old,b,p))
            # On 12 the inside argument first reads the first slot, which
            # restarts on I and K(w b). It thus tests the second slot there.
            ok = ((old == H and not probes) if w == (0,1)
                  else ep == H and 1 not in w)
            check_row(read(body,1), ok)
            seen['inside'] += 1
            if not probes and old == H and w == (0,1):
                seen['lost'] += 1
    for probes, old in product((False,True),(T,B)):
        def before(b,g,p):
            c = lam([S,S], lambda u,v: g(lam([o],lambda x: u(v(x)))))
            return witness(probes)(host2('before',b), c, unary(old,b,b))
        check_row(read(before,0), old == T)
        seen['before'] += 1
    print('two remaining', dict(seen))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    for arity in range(3):
        abstract_checks(arity)
    menu()
    typed()
    common()
    two()
