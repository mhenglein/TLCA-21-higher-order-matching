"""Typed checks and a direct realization of the latest-line choice in latest.md."""
from itertools import permutations, product

from copies import safe, supply as base_supply, witness
from insertion import observe
from joint import C
from lists import comp
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, word
from turns import Y, extends


def supply(t,b,pin):
    if t != 'r':
        return base_supply(t,b,pin)
    return lam([S,S,S,C], lambda a,f,w,c: c(lam([o],lambda z:f(a(z))), I))


def execute(x,t,b,z,values,g=None,pin=None):
    def before(a,m):
        return g(lam([o],lambda p:a(m(p))))
    def inside(a,m):
        if t in 'lr':
            return a(z)
        return a(m(z)) if t == 't' else m(a(z))
    e = lam([S,S], before if t == 'd' else inside)
    return x(supply(t,b,b if pin is None else pin),e,*values)


def probes():
    tables={}
    checks=0
    for t in "dtslr":
        tables[t]={}
        for rho in codes(2):
            for live in (False,True):
                vs,end=observe(3,lambda b,p,z,a,f,w:
                               supply(t,b,p if live else b)(a,f,w,lam([S,S],
                                      lambda *xs:word(rho,xs,z))))
                ls=''.join("afw"[j] for j in vs)
                if not live:
                    tables[t][rho]=(ls,end)
                else:
                    assert tables[t][rho]==(ls,'Z' if end=='H' else end)
                if t=='r':
                    assert (ls,end)==('fa' if 0 in rho else '','I')
                checks+=1
    print(checks,'probes on the five inputs')
    return tables


def layouts(tables):
    # Overestimate by choosing all local histories independently. A tied
    # site emitting the mark on every reader must be a first index event.
    total=one=0
    for idx in range(2):
        opts=[]
        passing=[]
        for t in 'tslr':
            choices={None}
            tab=tables[t]
            for rho in codes(2):
                if idx not in rho:
                    continue
                i=rho.index(idx)
                prev,ep=tab[rho[:i]]
                if ep!='I':
                    continue
                out,here=tab[rho[:i+1]]
                local=''.join(v for v in out if v not in prev)
                if here=='I':
                    passing.append(tuple(local))
                    if tab[rho][1]=='I':
                        full=tab[rho][0]
                        choices.add((local,''.join(v for v in full if v not in local),False))
                if i==len(rho)-1:
                    for k in range(1,len(local)+1):
                        choices.add((local[:k],prev,True))
            opts.append(choices)
        assert extends(passing)
        for rows in product(*opts):
            xs=[r for r in rows if r is not None]
            mark={u[-1] for u,_,last in xs if last}
            if len(mark)!=1:
                continue
            w=next(iter(mark))
            if not all(w in u for u,_,_ in xs):
                continue
            side=set().union(*(set(u) for u,_,_ in xs))-{w}
            off=sum(len(side & set(v)) for _,v,_ in xs)
            assert off<=1
            total+=1
            one+=off
    assert one
    print(total,'isolated marked tests,',one,'with an extra reading')


def obstruction():
    y,x=0,1
    raw=(((x,'f'),(x,'a'),(x,'w')),
         ((x,'w'),(x,'a'),(y,'f')),
         ((y,'f'),(y,'a')))
    opts=[''.join(p) for k in range(4) for p in permutations("faw",k)]
    count=0
    for ls in product(opts,repeat=3):
        ans=safe(raw,dict(zip("faw",ls)),[True,False,False])
        if ans:
            count+=1
            assert ans[0]['w']==ans[1]['w']==(x,'w')
    assert count
    print(len(opts)**3,'copying maps,',count,'preserve the lists, none split w')


def expected(n,parent):
    w=2*n+1
    s=[w]
    for i in reversed(range(n+1)):
        s.append(2*i)
        s.extend(2*k-1 for k in range(i+1,n+1) if parent[k]==i)
    def subtree(i):
        a=[2*i]
        for k in range(i+1,n+1):
            if parent[k]==i:
                a+=[2*k-1]+subtree(k)
        return a
    return dict(t=(tuple(range(w+1)),'Z'),s=(tuple(s),'I'),
                r=(tuple(subtree(0)),'I'),l=((0,),'I'))


def closed(x,n):
    rows=[]
    for t in "dtslr":
        def body(b,g,p):
            return execute(x,t,b,p if t in 'slr' else b,[I]*(2*n+2),g,p)
        row=read(body,t!='d')
        check_row(row,True)
        rows.append(row)
    assert normal(pack(rows))==normal(J)
    return len(rows)


def check_typed():
    terms=reads=rows=packed=0
    assert order(C)==3 and order(Y)==4 and order(J.ty)==4
    for n in range(1,6):
        for parent in product([None],*(range(i) for i in range(1,n+1))):
            x=witness(parent,set())
            assert order(x.ty)==5
            terms+=1
            for t,ans in expected(n,parent).items():
                assert observe(2*n+2,lambda b,p,z,*vs:execute(x,t,b,z,vs))==ans
                reads+=1
            # The first copying edit from copies.md now forces W on r
            # at one call. Check the changed open word.
            if n==1:
                edited=witness(parent,{1})
                assert observe(4,lambda b,p,z,*vs:execute(edited,'r',b,z,vs))==(
                    (0,1,2,3),'I')
            if n<=3 or parent[-1]==n-1:
                rows+=closed(x,n)
                packed+=1
    print(terms,'terms,',reads,'open readings,',rows,'closed rows,',
          packed,'packed equations')


def batch(parents, places):
    """One last activation at the root. Separate calls supply the other positions."""
    n,m=len(parents)-1,len(places)
    def root(y,e,*values):
        copies=values[2*n+1:2*n+1+m]
        def actual(u,v):
            def reserve(k,before,after):
                if k:
                    return y(I,copies[k-1],I,lam([S,S],lambda r,s:
                             reserve(k-1,{**before,k-1:r},[s]+after)))
                def lower(i,mark,pending):
                    old=[values[2*i]]+[pending[j] for j in range(i+1,n+1)
                                       if parents[j]==i]
                    old.extend(before[j] for j,p in enumerate(places) if p==i)
                    if not i:
                        return e(comp(old+[u]),mark)
                    return y(comp(old),values[2*i-1],mark,lam([S,S],lambda a,b:
                             lower(i-1,b,{**pending,i:a})))
                return lower(n,comp([v]+after),{})
            return reserve(m,{},[])
        return y(values[-2],comp(copies),values[-1],lam([S,S],actual))
    return lam([Y,C]+[S]*(2*n+3+m),root)


def simultaneous():
    total=reads=packed=rows=0
    for n in range(1,4):
        for ps in product([None],*(range(i) for i in range(1,n+1))):
            for m in (1,2,3):
                extra=tuple(range(2*n+1,2*n+1+m))
                for places in product(range(n+1),repeat=m):
                    x=batch(ps,places)
                    assert order(x.ty)==5
                    old=expected(n,ps)
                    w=2*n+m+2
                    # Delete the old mark. On s, after each anchor put
                    # the old child names and then the new requests there.
                    s=[w,w-1]
                    for i in reversed(range(n+1)):
                        s.append(2*i)
                        s.extend(2*k-1 for k in range(i+1,n+1) if ps[k]==i)
                        s.extend(v for v,j in zip(extra,places) if j==i)
                    def traverse(i):
                        out=[2*i]
                        for k in range(i+1,n+1):
                            if ps[k]==i:
                                out+=[2*k-1]+traverse(k)
                        out.extend(v for v,j in zip(extra,places) if j==i)
                        return out
                    r=traverse(0)+[w-1]
                    want=dict(t=(old['t'][0][:-1]+extra+(w-1,w),'Z'),
                              s=(tuple(s),'I'),r=(tuple(r),'I'),l=((0,),'I'))
                    for t,ans in want.items():
                        got=observe(w+1,lambda b,pin,z,*vs:execute(x,t,b,z,vs))
                        assert got==ans,(ps,places,t,got,ans)
                        reads+=1
                    total+=1
                    if m==3 and places==(n,0,1):
                        family=[]
                        for t in 'dtslr':
                            row=read(lambda b,g,p:execute(x,t,b,p if t in 'slr' else b,
                                     [I]*(w+1),g,p),t!='d')
                            check_row(row,True)
                            family.append(row)
                        assert normal(pack(family))==normal(J)
                        rows+=len(family)
                        packed+=1
    print(total,'simultaneous substitutions,',reads,'open readings,',
          rows,'closed rows,',packed,'packed equations')


if __name__=='__main__':
    layouts(probes())
    obstruction()
    check_typed()
    simultaneous()
