"""Typed controls and projection checks for labels.md, Python 3.9+."""
from itertools import permutations, product

from insertion import observe, scan
from joint import B, C, CS, H, T, val
from marks import passing, test
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, extract, word


def supply(kind, b, f, g, c):
    fg = lam([o], lambda x: f(g(x)))
    gf = lam([o], lambda x: g(f(x)))
    if kind == 'D':
        return c(I, fg)
    if kind == 'L':
        return c(I, K(b))
    if kind == 'B':
        return c(lam([o], lambda x: c(I, gf)), K(b))
    assert kind == 'R'
    return c(K(b), lam([o], lambda x: c(fg, I)))


def probes():
    tabs = {k: {w: observe(2, lambda b, p, z, f, g: supply(
        k, b, f, g, lam([S, S], lambda *v: word(w, v, z))))
        for w in codes(2)} for k in 'DLBR'}
    assert [test(tabs[k], 2) for k in 'DLBR'] == [0, 0, 1, 1]
    expected = {
        'D': ['z', 'z', 'fgz', 'fgz', 'fgz'],
        'L': ['z', 'z', 'b', 'b', 'b'],
        'B': ['z', 'z', 'b', 'gfz', 'b'],
        'R': ['z', 'b', 'z', 'b', 'fgz']}
    for k, tab in tabs.items():
        for w, ans in zip(codes(2), expected[k]):
            xs, e = passing(tab, w)
            assert ''.join('fg'[i] for i in xs) + {'I':'z', 'Z':'b'}[e] == ans
    print('20 open probes and full scans')
    return tabs


def test_triples():
    un = [v for v in product((B,T,H), repeat=3) if B in v or v == (T,T,T)]
    args = list(product(un, repeat=2))
    hits = [{c: sum(val(c, a[j], b[j]) << i for i,(a,b) in enumerate(args))
             for c in CS} for j in range(3)]
    rel = [(x,y,z) for x,y,z in product(CS, repeat=3)
           if not hits[0][x] & hits[1][y] & hits[2][z]]
    assert len(un) == 20 and len(rel) == 359

    def comp(a, b):
        return b if a == T else a

    count = 0
    for f,g in args:
        for x,y,z in rel:
            d = val(x, T, comp(f[0], g[0]))
            t = val(y, val(y, T, comp(g[1], f[1])), B)
            s = val(z, B, val(z, comp(f[2], g[2]), T))
            l = val(z, T, B)
            s2 = val(y, B, val(y, comp(f[1], g[1]), T))
            assert not d or not (t and s or t and l or s2 and l)
            count += 3
    print(count, 'tests of preservation on related unary and callback triples')


def labels(tabs):
    # P consists of D,L and A of B,R. Cut A after any prefix.
    # Allow an additional name seen on D only. Keep the placements
    # surviving on P or on a visible A prefix. Vary the actual P order.
    count = changed = passes = 0
    for old_b, old_r in product(codes(2), repeat=2):
        on_a = set(old_b + old_r)
        for d in [(0,1), (1,2), (0,1,2)]:
            for l in [(), (0,), (1,), (0,1)]:
                for assign in product(codes(2), repeat=3):
                    def placed(seq):
                        return tuple(i for x in seq for i in assign[x])
                    if any(passing(tabs[k], placed(seq))[1] != 'I'
                           for k,seq in [('B',old_b), ('R',old_r)]):
                        continue
                    for k,seq in [('D', d), ('L', l)]:
                        F = tuple(sorted(set(placed(seq))))
                        out, e = passing(tabs[k], F)
                        lost = tuple(x for x in seq if x in on_a)
                        changed += passing(tabs[k], placed(lost)) != (out, e)
                        for perm in permutations(seq):
                            stream = []
                            for x in perm:
                                stream.append(('x',x))
                                stream.extend(('v',i) for i in assign[x])
                            got, end = scan(tabs[k], stream, 'I')
                            assert end == e
                            if e == 'I':
                                assert set(got) == ({('x',x) for x in seq} |
                                                    {('w',x) for x in out})
                                passes += 1
                            count += 1
    assert 0 < changed and 0 < passes < count
    print(count, 'projected scans,', passes, 'pass,', changed,
          'changed predictions after wrongly discarding P-only placements')


def typed():
    ty = arrow(S, S, C, o)

    def obs(k, b, g, p):
        if k == 'D':
            return lam([S,S], lambda u,v: g(lam([o],lambda x:u(v(x)))))
        if k == 'B':
            return lam([S,S], lambda u,v:u(v(b)))
        if k == 'R':
            return lam([S,S], lambda u,v:v(u(b)))
        if k == 'L':
            return lam([S,S], lambda u,v:u(p))
        assert k == 'J'
        return lam([S,S], lambda u,v:v(p))

    for k, expected in [('B', ((1,0),'Z')), ('R', ((0,1),'Z')),
                        ('L', ((),'H')), ('J', ((0,1),'H'))]:
        assert extract(2,lambda b,p,f,g:supply(
            'D' if k=='J' else k, b, f, g, obs(k,b,None,p))) == expected
    for mode, fail in [('all',''), ('bare','BR'), ('change','J')]:
        x = lam([ty, C, S, S], lambda y,e,a,d:e(I,I) if mode=='bare' else y(a,d,e))
        assert order(x.ty)==5 and order(J.ty)==4
        rows = []
        for k in 'DBRLJ':
            def body(b,g,p):
                y = lam([S,S,C], lambda u,v,c:supply('D' if k=='J' else k,b,u,v,c))
                a,d = {'D':(I,I),'B':(K(b),K(p)),'R':(K(p),K(b)),
                       'L':(K(b),K(b)),'J':(K(b) if mode=='change' else I,I)}[k]
                return x(y,obs(k,b,g,p),a,d)
            row = read(body,k!='D')
            check_row(row,k not in fail)
            rows.append(row)
        assert (normal(pack(rows)) == normal(J)) == (not fail)
    print('four open supplies, 15 typed rows and three packed J products')


if __name__ == '__main__':
    tabs = probes()
    typed()
    test_triples()
    labels(tabs)
