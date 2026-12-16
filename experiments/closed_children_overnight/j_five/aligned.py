"""Controls for aligned.md. Python 3.9, no packages."""
from collections import Counter, deque
from itertools import product

from colours import guarded
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import C, P, Y, check_row, left, read, right
from silent import supply


def trim(a, b):
    return tuple(0 if x==0 else y for x,y in zip(a,b))


def aligned(a,b):
    return all(x==y or min(x,y)<2 for x,y in zip(a,b))


def paths():
    # A state at a node records the current lists of reachable rows.
    # Instead of enumerating trees, close the triples of truth values
    # at the common root under every choice of local head.
    stats=Counter()
    for arities in [(2,1), (2,2,1), (3,1,0)]:
        before=product(*((0,*range(2,2+m)) for m in arities))
        for a in before:
            for b in product(*(range(m+2) for m in arities)):
                # Leaves b and a g head. Only the before value can hit
                # at a g. Either truth is possible for its body.
                triples={(0,0,0),(1,0,0)}
                data=list(zip(a,b,trim(a,b)))
                while True:
                    n=len(triples)
                    for m,t in zip(arities,data):
                        for cs in product(tuple(triples),repeat=m):
                            triples.add(tuple(x if x<2 else cs[x-2][i]
                                              for i,x in enumerate(t)))
                    if n==len(triples):
                        break
                loss=(1,1,0) in triples
                if aligned(a,b):
                    assert not loss
                    stats['aligned']+=1
                    if b!=trim(a,b) and (1,1,1) in triples:
                        stats['nontrivial']+=1
                else:
                    stats['conflicting']+=1
                    stats['loss']+=loss
    assert stats['nontrivial'] and stats['loss']
    print('prefix',dict(stats))


def high(i,b,p):
    return (K(K(b)),K(K(p)),left,right)[i]


def unary(i,b,p):
    return (K(b),K(p),I)[i]


def boundary():
    T=arrow(P,P,S,o)
    A=arrow(T,o)
    assert (order(T),order(A))==(3,4)

    def test(i,b,g):
        def call(u,f,h):
            first=[g(h),g(lam([o],lambda x:f(x,x))),g(h)][i]
            return u(first,f(b if i==2 else h(b),b))
        return lam([P,P,S],call)

    def y(b):
        return lam([T],lambda c:c(left,K(K(b)),lam([o],
                      lambda z:c(right,left,K(z)))))
    t=lam([A,T],lambda a,c:a(c))
    assert order(t.ty)==5
    for i in range(3):
        check_row(read(lambda b,g,p:t(y(b),test(i,b,g)),0),i==0)
    ok=[]
    for level,lst in [(0,[(u,f,h) for u,f,h in product(
            (0,2,3),(0,2,3),(0,2))]),(1,list(product(range(4),range(4),range(3))))]:
        masks=[]
        for i in range(3):
            hits=set()
            for u,f,h in lst:
                row=read(lambda b,g,p:test(i,b,g)(high(u,b,p),high(f,b,p),
                                                   unary(h,b,p)),level)
                hit=(level and u==1) or (u==2 and not level and
                    (f>=2 if i==1 else h==2)) or (u==3 and level and
                    (f==1 or (f==2 and i!=2 and h==1)))
                check_row(row,bool(hit))
                if hit:
                    hits.add((u,f,h))
            masks.append(hits)
        ok.append(masks)
    assert ok[0][0]-ok[0][1]=={(2,0,2)} and ok[1][0]<=ok[1][1]
    assert ok[0][0]<=ok[0][2] and ok[1][0]-ok[1][2]=={(3,2,1)}
    assert (3,0,1) not in ok[1][0]
    print('forced disagreement',3*(1+18+48),'typed tests')


Z=arrow(G,o)
E=arrow(P,S,S,P,S,o)


def worked():
    def sender(fixed,b):
        def body(y,z,e):
            def loop(F,h,k,f,v):
                if not fixed:
                    return e(F,h,k,f,v)
                dead=K(K(b))
                aux=e(dead,h,k,dead,v)
                def select(s,t):
                    w=F(f(s,aux),f(aux,t))
                    return f(w,h(w))
                return e(F,h,k,lam([o,o],select),v)
            return y(lam([P,S],lambda F,h:z(lam([S],lambda k:
                         y(lam([P,S],lambda f,v:loop(F,h,k,f,v)))))))
        return lam([Y,Z,E],body)

    def receiver(i,b,g):
        def end(F,h,k,f,v):
            if i==0:
                return g(lam([o],lambda x:F(f(x,b),b)))
            if i==1:
                return h(v(g(lam([o],lambda x:F(b,f(b,x))))))
            return k(g(I))
        return lam([P,S,S,P,S],end)

    def trial(i,fixed,b,g):
        term=sender(fixed,b)
        assert [order(t) for t in (Y,Z,E,term.ty,J.ty)]==[4,4,3,5,4]
        z=lam([G],lambda d:d(I) if i!=2 else d(K(d(I))))
        return term(supply(min(i,1),b,g),z,receiver(i,b,g))

    for fixed in (False,True):
        rows=[read(lambda b,g,p:trial(i,fixed,b,g),0) for i in range(3)]
        for r in rows:
            check_row(r,True)
        assert normal(pack(rows))==normal(J)
    # Check the actual inside rows, before and after the allowed edit.
    for i,old,k,new in [(1,(0,1),2,(0,1)),(1,(0,1),2,(3,2)),
                        (1,(3,2),2,(0,1)),(2,(0,0),1,(3,2)),
                        (2,(0,0),1,(0,1)),(2,(0,0),1,(0,0))]:
        for aux in (False,True):
            def r(b,g,p):
                F,h=old
                f,v=new
                return receiver(i,b,g)(high(0 if aux else F,b,p),unary(h,b,p),
                         unary(k,b,p),high(0 if aux else f,b,p),unary(v,b,p))
            check_row(read(r,1),True)
    assert guarded(3,0,0,[0,1],1)==0
    print('repeated restart',6,'before,',12,'inside,',2,'packed')


def repeats():
    stats=Counter()
    for m in range(2,6):
        # Every j is a restart index. Only the new cases (an old O
        # from a second before row) are changed from cache.py.
        for j in range(m):
            weak=(0,)*(1+m)
            passed=(2+j,)+tuple(2 if k==j else 0 for k in range(m))
            answered=(0,)+tuple(int(k==j) for k in range(m))
            for a in (weak,passed):
                for b in (passed,answered):
                    assert aligned(a,b)
                    actual=trim(a,b)
                    for xs in product((0,1),repeat=m):
                        out=guarded(b[0],a[0],a[1+j],xs,1)
                        if b[0] and out<xs[j]:
                            assert a==weak and actual==weak
                            stats['untrimmed loss']+=1
                        if actual[0]:
                            assert out>=xs[j]
                        stats['checks']+=1
    assert stats['untrimmed loss']
    print('restart pairs',dict(stats))


def budgets():
    # Every DAG on at most four vertices after choosing a topological order.
    total=states=length=sharp=0
    for n in range(1,5):
        edges=[(i,j) for i in range(n) for j in range(i+1,n)]
        for flags in product((0,1),repeat=len(edges)):
            total+=1
            adj=[set() for _ in range(n)]
            for b,(i,j) in zip(flags,edges):
                if b:
                    adj[i].add(j)
            bound=[1]*n
            for i in range(n):
                for j in adj[i]:
                    bound[j]+=bound[i]
            init=(frozenset(),(0,)*n)
            seen={init}
            q=deque([init])
            while q:
                stored,counts=q.popleft()
                for i in range(n):
                    if i in stored:
                        continue
                    next_counts=tuple(c+(j==i) for j,c in enumerate(counts))
                    assert all(c<=b for c,b in zip(next_counts,bound))
                    t=((stored|{i})-adj[i],next_counts)
                    if t not in seen:
                        seen.add(t)
                        q.append(t)
            states+=len(seen)
            best=max(sum(c) for _,c in seen)
            length=max(best,length)
            sharp+=best==sum(bound)
    print('budgets',total,'graphs,',states,'states,',sharp,'tight, maximum',length)


if __name__=='__main__':
    paths()
    boundary()
    worked()
    repeats()
    budgets()
