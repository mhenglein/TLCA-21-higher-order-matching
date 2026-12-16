"""Finite tests of the restored full-reader positions in restore.md."""
from itertools import permutations, product
from random import Random

from faces import classify
from insertion import observe, scan
from joint import C
from lists import comp
from replay import I, J, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, word

Y=arrow(S,S,C,o)


def supply(t):
    def call(a,b,c):
        if t=='r':
            return c(a,I)
        if t=='l':
            return c(b,I)
        return c(I,comp([b,a] if t=='s' else [a,b]))
    return lam([S,S,C],call)


def evaluate(x,t,z,values,g=None):
    def enter(u,v):
        if t=='q':
            return g(lam([o],lambda p:u(v(p))))
        return u(z) if t in 'rl' else v(z)
    return x(supply(t),lam([S,S],enter),*values)


def witness(left,right,other,recover=True):
    n=len(left)
    def term(y,e,*xs):
        a,b,h=[comp([xs[i] for i in ls]) for ls in (left,right,other)]
        def main(u2,v2):
            return y(a,v2,lam([S,S],lambda u1,v1:
                     y(comp([v1,h]),I,lam([S,S],lambda u0,v0:
                       e(comp([u0,u1,u2]),v0)))))
        return y(b,I,lam([S,S],main)) if recover else main(I,b)
    return lam([Y,C]+[S]*n,term)


def typed():
    assert order(Y)==4 and order(C)==3 and order(J.ty)==4
    assert classify(('ab','ba'),set('ab'))[0]=='obstruction'
    probes=terms=reads=bad=closed=packed=0
    for t in 'qtsrl':
        for rho in codes(2):
            w=observe(2,lambda b,p,z,a,c:supply(t)(a,c,lam([S,S],
                      lambda *vs:word(rho,vs,z))))
            if t in 'rl':
                letters=(int(t=='l'),) if 0 in rho else ()
            else:
                letters=((1,0) if t=='s' else (0,1)) if 1 in rho else ()
            assert w==(letters,'I')
            probes+=1
    rng=Random(211219)
    for n in range(1,7):
        orders=list(permutations(range(n)))
        if n<=3:
            family=list(product(orders,repeat=3))
        else:
            family=[tuple(rng.choice(orders) for _ in range(3)) for _ in range(90)]
        for j,(a,b,h) in enumerate(family):
            x=witness(a,b,h)
            assert order(x.ty)==5
            for t,ls in zip('tsrl',[a,b,h,()]):
                got=observe(n,lambda base,p,z,*vs:evaluate(x,t,z,vs))
                assert got==(ls,'I'),(a,b,h,t,got)
                reads+=1
            terms+=1
            naive=witness(a,b,h,False)
            assert observe(n,lambda base,p,z,*vs:evaluate(naive,'l',z,vs))==(b,'I')
            bad+=1
            if j%10==0:
                rows=[]
                for t in 'qtsrl':
                    row=read(lambda base,g,p:evaluate(x,t,p,[I]*n,g),t!='q')
                    check_row(row,True)
                    rows.append(row)
                assert normal(pack(rows))==normal(J)
                packed+=1
                closed+=len(rows)
    print(probes,'typed probes,',terms,'terms,',reads,'open words,',
          bad,'failed short edits,',closed,'closed rows,',packed,'packed equations')


def graph():
    """At equal graph the set reachable from a strict successor shrinks."""
    exits=events=returned=0
    for m in range(1,4):
        pts=range(m)
        def reach(g):
            r=[{i}|{j for j in pts if (i,j) in g} for i in pts]
            for k in pts:
                for i in pts:
                    if k in r[i]:
                        r[i].update(r[k])
            return r
        for mask in range(1<<(m*m)):
            old={(i,j) for i,j in product(pts,repeat=2) if mask>>(i*m+j)&1}
            R=reach(old)
            for t,c,d in product(pts,repeat=3):
                new=old|{(t,c),(c,d)}
                A=reach(new)
                events+=1
                if t in A[d]:
                    assert d in A[t] and c in A[d] and c in A[t]
                    returned+=1
                    continue
                if old==new:
                    assert A[d]<R[t]
                before=(m*m-len(old))*m+len(R[t])
                after=(m*m-len(new))*m+len(A[d])
                assert 1<=after<before<=m*(m*m+1)
                exits+=1
    print(events,'graph comparisons,',exits,'strict descents,',returned,
          'returns')


def packet_table(kind):
    # The virtual pivot is index 2. Require a neighbour 1 on a prescribed
    # side, or require the pivot before the exterior source 3.
    tri=arrow(S,S,S,o)
    def build(b,p,z,a,rho):
        c=lam([S,S,S],lambda *ws:word(rho,ws,z))
        stop=lam([o],lambda x:b)
        if kind in ('left','right'):
            again=lam([o],lambda x:c(I,a,I))
            return c(again,stop,I) if kind=='left' else c(stop,again,I)
        before,after=kind
        carry=a if after else I
        return c(I,lam([o],lambda x:c(I,I,carry)),stop) if before else c(I,I,carry)
    assert order(arrow(S,tri,o))==4
    return {rho:observe(1,lambda b,p,z,a:build(b,p,z,a,rho)) for rho in codes(3)}


def packets():
    rng=Random(211220)
    kinds=['left','right']+list(product([False,True],repeat=2))
    tabs={k:packet_table(k) for k in kinds}
    steps=checks=failed=0
    for length in range(1,9):
        for _ in range(60):
            m=rng.randrange(2,7)
            labels=[set(rng.sample(range(m),rng.randrange(1,m+1)))
                    for _ in range(length+1)]
            directions=['left','right']+[rng.choice(['left','right'])
                                          for _ in range(rng.randrange(4))]
            held={}
            all_steps=list(range(length))
            # On a core reader the old comparison straddles the whole
            # chosen region. The active position is between lo and hi.
            for i,side in enumerate(directions):
                names=[('nbr',j) for j in rng.sample(all_steps,length)]
                pivots=[('pivot',j) for j in rng.sample(all_steps,length)]
                middle=['lo',('act',0),'hi']+pivots
                held['s',i]=names+middle if side=='left' else middle+names
            # Each later use gets an earlier exterior band. All visible
            # loads must end up earlier than the hidden band in use.
            for i in range(m):
                ls=['visible']
                for j in reversed(all_steps):
                    if i in labels[j]:
                        ls.append(('pivot',j))
                    ls.extend([('a',j),('src',j),('b',j)])
                if i in labels[0]:
                    ls.append(('act',0))
                held['e',i]=ls
            for j in all_steps:
                steps+=1
                for (region,i),old in held.items():
                    idx={('nbr',j):0,('act',j):1,('pivot',j):1,('src',j):2}
                    kind=directions[i] if region=='s' else (i in labels[j],i in labels[j+1])
                    def replay(shadow):
                        stream=[]
                        for x in old:
                            if not shadow and x==('pivot',j):
                                continue
                            stream.append(('v',idx[x]) if x in idx else ('x',x))
                        ls,end=scan(tabs[kind],stream,'I')
                        return [('act',j+1) if k=='w' else v for k,v in ls],end
                    got,end=replay(True)
                    assert end=='I'
                    expected=[]
                    for x in old:
                        if region=='s' and x==('act',j):
                            expected.append(('act',j+1))
                        elif region=='e' and x==('src',j) and kind[1]:
                            expected.append(('act',j+1))
                        elif x not in idx:
                            expected.append(x)
                    assert got==expected,(region,i,j,old,got,expected)
                    if region=='e' and kind[0]:
                        assert replay(False)[1]=='Z'
                        failed+=1
                    checks+=1
                    held[region,i]=got
    print(len(kinds)*len(codes(3)),'packet probes,',steps,'transfers,',
          checks,'track comparisons,',failed,'failures without the upper copy')


if __name__=='__main__':
    typed()
    graph()
    packets()
