"""Finite checks and typed family for shadows.md. Python 3.9+."""
from itertools import permutations, product

from cursor import supply
from insertion import observe, scan
from joint import B, C, CS, H, T, W, Y, val
from probes import apply
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, reduced, word


def finish(mode, b, p, c):
    if mode == 'D':
        return c(I,I)
    if mode == 'T':
        return c(K(c(I,K(p))), K(b))
    if mode == 'O':
        return c(K(b),K(b))
    assert mode == 'Q'
    return c(K(b),K(c(I,I)))


def tables():
    tabs = {k: {rho: observe(0,lambda b,p,z:finish(
        k,b,p,lam([S,S],lambda *v:word(rho,v,z)))) for rho in codes(2)}
        for k in 'DTOQ'}
    expected = {'D':'IIIII','T':'IIZHZ','O':'IZZZZ','Q':'IZIZI'}
    for k in tabs:
        for rho,e in zip(codes(2),expected[k]):
            assert tabs[k][rho] == ((),e)
            assert scan(tabs[k],[('v',i) for i in rho],'I') == ((),e)
    for c in CS:
        d = val(c,T,T)
        assert val(c,B,B) <= d and val(c,B,d) <= d
    rel = [v for v in product((B,T,H),repeat=3) if B in v or v==(T,)*3]
    assert (T,H,T) not in rel and len(rel)==20
    count = 0
    for f,g,h in product((B,T,H),repeat=3):
        for c,d in product(CS,repeat=2):
            # Evaluate the arguments actually passed by y_j and by finish.
            assert (T,apply(g,B),B) in rel and (f,B,apply(h,val(d,T,T))) in rel
            assert (T,val(c,T,H),B) in rel and (T,B,val(d,T,T)) in rel
            count += 1
    print('20 final probes,',count,'argument checks for both heads')
    return tabs


def template(n,omit,shadow=True):
    e_ty = arrow(*([S]*(n+1)+[o]))

    def root(*args):
        ys, e, z = args[:-2], args[-2], args[-1]

        def go(j,a,ks):
            if not j:
                return e(a,*ks)
            if j==omit:
                return go(j-1,a,ks)
            return ys[j-1](a,lam([S,S],lambda u,v:go(
                j-1,u,[lam([o],lambda x,k=k:k(v(x))) if i>j else k
                       for i,k in enumerate(ks,1)])))

        def main(u,v):
            return go(n-1,lam([o],lambda x:u(v(x))),
                      [I]*(n-1)+[v if shadow else I])
        return z(lam([S,S],main))
    return lam([W]*(n-1)+[e_ty,Y],root)


def typed():
    count = packed = 0
    for n in range(1,7):
        variants = [(None,True),(None,False)] + [(j,True) for j in range(1,n)]
        for omit,shadow in variants:
            x = template(n,omit,shadow)
            assert order(x.ty)==5 and order(Y)==order(W)==order(J.ty)==4
            rows = []
            for i in range(-1,n+1):
                def body(b,g,p):
                    def kind(j):
                        if i<=0:
                            return 'D' if i<0 else 'A'
                        return 'L' if i==j else 'G'

                    def observer(a,*ks):
                        if i<0:
                            return g(lam([o],lambda x:a(word(range(n),ks,x))))
                        if i==0:
                            return a(b)
                        return ks[i-1](a(p))
                    ys = [lam([S,C],lambda f,c:supply(kind(j),b,f,c))
                          for j in range(1,n)]
                    mode = 'D' if i<0 else 'T' if i==0 else 'Q' if i==n else 'O'
                    return x(*ys,lam([S]*(n+1),observer),lam(
                        [C],lambda c:finish(mode,b,p,c)))
                row = read(body,i>=0)
                check_row(row,i!=omit and (shadow or i!=n))
                rows.append(row)
                count += 1
            assert (normal(pack(rows))==normal(J)) == (omit is None and shadow)
            packed += 1
    print(count,'rows by two evaluators and',packed,'packed equations')


def order_test(w,a):
    p = 0
    while p<min(len(w),len(a)) and w[p]==a[p]:
        p += 1
    return not set(w).intersection(a[p:])


def boundaries():
    pairs = cuts = 0
    for wi,a in product(codes(4),repeat=2):
        good = order_test(wi,a)
        first = next((j for j,x in enumerate(a) if x not in wi),len(a))
        # Need every attached letter through the cursor to be first
        # on the P list, even if no earlier event has read any letter.
        assert good == (wi[:first]==a[:first] and set(a[first:]).isdisjoint(wi))
        if not good:
            continue
        pairs += 1
        for mask in range(16):
            previous = {i for i in range(4) if mask>>i&1}
            visible = tuple(i for i in wi if i not in previous)
            for j in range(first+1):
                left = tuple(i for i in a[:j] if i not in previous)
                assert visible[:len(left)] == left
                cuts += 1
    assert not order_test((0,1),(1,)) and not order_test((0,1),(1,0))
    print(pairs,'of 4225 list pairs passed,',cuts,'P cuts after deletions')


def masks(tabs):
    # Compare all orders on one P reader. The shadow placements can
    # take either of two intervals. Real positions are later in the
    # same interval, possibly before some other shadows.
    count = changed = 0
    for n in range(1,5):
        for indices in product(range(2),repeat=n):
            for cut in range(n+1):
                for perm in permutations(range(n)):
                    for real in permutations(range(n)):
                        group = set(perm[:cut])
                        merged = (perm[:cut]+tuple(j for j in real if j in group)
                                  +perm[cut:]+tuple(j for j in real if j not in group))
                        expect = reduced(indices[j] for j in perm)
                        assert reduced(indices[j] for j in merged)==expect
                        assert set(real)==set(perm)
                        q = tabs['Q']
                        changed += q[expect]!=q[reduced(indices[j] for j in real)]
                        count += 1
    assert changed and tabs['T'][0,1][1]=='H' and tabs['Q'][1,0][1]=='I'
    print(count,'shadow orders,',changed,'different Q results if left unmasked')


if __name__ == '__main__':
    tabs = tables()
    typed()
    boundaries()
    masks(tabs)
