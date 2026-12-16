"""Small typed and finite checks for cursor.md. Python 3.9+."""
from itertools import product

from insertion import observe, scan
from joint import B, C, CS, H, T, W, val
from probes import apply
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, word


def supply(k, b, w, c):
    if k == 'D':
        return c(I, w)
    if k == 'A':
        return c(K(w(b)), K(b))
    if k == 'L':
        return c(I, K(b))
    if k == 'G':
        return c(K(b), lam([o], lambda x: w(c(I, I))))
    # A delayed emission at the second index, supported by index 1.
    if k == 'F':
        return c(w, I)
    assert k == 'R'
    return c(lam([o], lambda x: c(I, K(w(b)))), K(b))


def probes():
    tables = {k: {rho: observe(1, lambda b,p,z,w: supply(
        k,b,w,lam([S,S],lambda *v:word(rho,v,z)))) for rho in codes(2)}
        for k in 'DALGFR'}
    expected = {
        'D': ['z', 'z', 'wz', 'wz', 'wz'],
        'A': ['z', 'wb', 'b', 'wb', 'b'],
        'L': ['z', 'z', 'b', 'b', 'b'],
        'G': ['z', 'b', 'wz', 'b', 'wz'],
        'F': ['z', 'wz', 'z', 'wz', 'wz'],
        'R': ['z', 'z', 'b', 'wb', 'b']}
    for k in expected:
        for rho, answer in zip(codes(2), expected[k]):
            out, end = tables[k][rho]
            assert 'w'*len(out) + {'I':'z','H':'p','Z':'b'}[end] == answer
            assert scan(tables[k], [('v',i) for i in rho], 'I') == (
                tuple(('w',i) for i in out), end)
    print('30 open probes and full scans')
    return tables


def delayed(tabs):
    # t:R, P:F. The delayed event is at 2, but the P position comes
    # from 1. Use separate left copies with only 1 seen on t.
    w = (('w',0),)
    a, b = ('v',0), ('v',1)
    mid = ('x',0)
    assert scan(tabs['R'], [a,mid,b], 'I') == ((mid,)+w,'Z')
    assert scan(tabs['F'], [a,mid,b], 'I') == (w+(mid,),'I')
    assert scan(tabs['R'], [a], 'I') == ((),'I')
    assert scan(tabs['F'], [a], 'I') == (w,'I')
    # t:A, P:G. Use that P-only left copy at 2 and the cursor at 1.
    assert scan(tabs['A'], [a], 'I') == (w,'Z')
    assert scan(tabs['G'], [b,a], 'I') == (w,'I')
    assert scan(tabs['A'], [b,a], 'I') == ((),'Z')  # wrong t presence
    assert scan(tabs['G'], [a,b], 'I') == ((),'Z')  # wrong P order
    print('delayed promotion, P-only left copy and both wrong placements')


def relation():
    base = [x for x in product((B,H), repeat=4) if not all(x)]
    rel = {v for v in product((B,T,H),repeat=4)
           if all(not all(map(apply,v,x)) for x in base)}
    assert rel == {v for v in product((B,T,H),repeat=4)
                   if B in v or v == (T,)*4}
    assert (T,H,T,T) not in rel
    # Check all possible second arguments on G, even without assuming
    # relatedness of callback inputs. Their Z at t suffices.
    checks = 0
    for s,l in [(T,B),(B,T),(B,B)]:
        for f,t,h,k in product((B,T,H), repeat=4):
            assert (T,apply(t,B),s,l) in rel
            assert (f,B,h,k) in rel
            checks += 1
    order_checks = 0
    for c, f in product(CS, (B,T,H)):
        d = val(c,T,f)
        assert val(c,T,B) <= d
        assert val(c,B,apply(f,val(c,T,T))) <= d
        order_checks += 1
    print(len(rel), 'related unary quadruples,', checks,
          'argument pairs and', order_checks, 'supply comparisons')


def support(tabs):
    # State records only protected readers of the cursor in this
    # family. For each j choose which k_i receive an earlier index 2.
    checks = 0
    for n in range(1,7):
        all_p = (1 << n)-1
        dist = {all_p: 0}
        todo = [all_p]
        for old in todo:
            for j,guards in product(range(n),range(1<<n)):
                new = 0
                for i in range(n):
                    stream = ([('v',1)] if guards >> i & 1 else []) + (
                              [('v',0)] if old >> i & 1 else [])
                    out, end = scan(tabs['L' if i==j else 'G'],stream,'H')
                    if end != 'H':
                        break
                    if out:
                        new |= 1<<i
                else:
                    checks += 1
                    assert old & ~(new | 1<<j) == 0
                    if new not in dist:
                        dist[new] = dist[old]+1
                        todo.append(new)
        assert min(d for x,d in dist.items() if not x & (x-1)) == n-1
    print(checks, 'passing reader transitions for n=1..6, distances 0..5')


def template(n, omit):
    def root(*params):
        ys, e, h = params[:-2], params[-2], params[-1]

        def go(j,a,ks):
            if j == 0:
                return e(a,*ks)
            if j == omit:
                return go(j-1,a,ks)

            def body(u,v):
                ls = [lam([o],lambda x,k=k:k(v(x))) if i>j else k
                      for i,k in enumerate(ks,1)]
                return go(j-1,u,ls)
            return ys[j-1](a,lam([S,S],body))
        last = lam([o],lambda z:ys[-1](K(h),lam([S,S],lambda u,v:u(z))))
        return go(n-1,last,[I]*n)
    return lam([W]*n+[arrow(*([S]*(n+1)+[o])),o],root)


def typed():
    count = packed = 0
    for n in range(1,7):
        for omit in range(n):  # 0 means the full witness
            x = template(n,omit)
            assert order(W) == order(J.ty) == 4 and order(x.ty) == 5
            rows = []
            for i in range(-1,n+1):
                def body(b,g,p):
                    def kind(j):
                        if i < 0:
                            return 'D'
                        if i == 0:
                            return 'A'
                        return 'L' if i==j else 'G'

                    def observer(a,*ks):
                        if i < 0:
                            return g(lam([o], lambda z: a(word(range(n),ks,z))))
                        if i == 0:
                            return a(b)
                        return ks[i-1](a(p))
                    ys = [lam([S,C],lambda f,c:supply(kind(j),b,f,c))
                          for j in range(1,n+1)]
                    return x(*ys,lam([S]*(n+1),observer),p)
                row = read(body,i>=0)
                check_row(row,not omit or i!=omit)
                rows.append(row)
                count += 1
            assert (normal(pack(rows)) == normal(J)) == (omit == 0)
            packed += 1
    print(count, 'typed rows in two evaluators and', packed, 'packed equations')


if __name__ == '__main__':
    tabs = probes()
    delayed(tabs)
    relation()
    support(tabs)
    typed()
