"""Typed probes for the two words at a before source. Python 3.9+."""
from itertools import product
from random import Random

from insertion import observe, scan
from joint import C
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, reduced, word


def read_pair(n,body):
    # b=0, g=1, the n unary letters at 2..n+1 and the binder at n+2.
    def peel(node):
        xs=[]
        h,args=node
        while 2<=h<2+n:
            assert len(args)==1
            xs.append(h-2)
            h,args=args[0]
        return reduced(xs),h,args
    outer,h,args=peel(normal(lam([o,G]+[S]*n,body))[1])
    if h!=1:
        return None
    assert len(args)==1
    inner,h,args=peel(args[0])
    if h!=n+2:
        return None
    assert not args
    return outer,tuple(x for x in inner if x not in outer)


def normalize(ctx,k,m,left,right):
    """Letters 0..k-1 are slots. The next m are surviving unary names."""
    def term(b,g,w0,w1,*ls):
        def continuation(*vs):
            return word(left,vs+ls,g(lam([o],lambda x:word(right,vs+ls,x))))
        return ctx(b,w0,w1,lam([S]*k,continuation))
    return read_pair(2+m,term)


def tables(ctx,k):
    outer={}
    inner={}
    for rho in codes(k):
        def evaluate(b,p,z,w0,w1):
            return ctx(b,w0,w1,lam([S]*k,lambda *vs:word(rho,vs,z)))
        outer[rho]=observe(2,evaluate)
        if outer[rho][1]=='I':
            for j in range(k):
                probe=normalize(ctx,k,0,rho,(j,))
                if probe:
                    assert outer[rho][0]==probe[0]
                inner[rho,j]=None if probe is None else probe[1]
    return outer,inner


def run(tab,k,left,right):
    outer,inner=tab
    stream=[('v',i) if i<k else ('x',i-k) for i in left]
    first,end=scan(outer,stream,'H')
    if end!='H':
        return None
    xs=tuple(i if tag=='w' else i+2 for tag,i in first)
    rho=reduced(i for i in left if i<k)
    ys=[]
    for j in reduced(right):
        if j<k:
            add=inner[rho,j]
            if add is None:
                return None
            ys.extend(add)
        else:
            ys.append(2+j-k)
    return xs,tuple(i for i in reduced(ys) if i not in xs)


def build(rng,k,depth):
    """Open terms in w0,w1,C. Include re-entry and capture of a prior argument."""
    def expression(d,bound):
        base=('var',rng.randrange(-1,bound))
        if d and rng.randrange(3):
            base=('call',tuple(expression(d-1,bound+1) for _ in range(k)))
        for _ in range(rng.randrange(3)):
            base=('letter',rng.randrange(2),base)
        return base
    tree=('call',tuple(expression(depth,1) for _ in range(k)))

    def evaluate(b,w0,w1,c):
        def go(t,env):
            if t[0]=='var':
                return b if t[1]==-1 else env[t[1]]
            if t[0]=='letter':
                return (w0,w1)[t[1]](go(t[2],env))
            def fn(child):
                return lam([o],lambda v:go(child,env+(v,)))
            return c(*(fn(a) for a in t[1]))
        return go(tree,())
    return evaluate


def reentry():
    def ctx(b,u,v,c):
        return c(I,lam([o],lambda x:c(K(u(x)),K(b))))
    tab=tables(ctx,2)
    assert tab[1][(),1] is None
    assert tab[1][(0,),1]==(0,)
    # Free a is read outside and also under g via the repeated callback.
    example=(2,0,3),(4,1)
    assert run(tab,2,*example)==normalize(ctx,2,3,*example)==((2,3),(4,0))
    assert not normalize(ctx,2,0,(),(1,))
    return ctx


def checks():
    rng=Random(211223)
    tests=passes=losses=depends=overlap=0
    for k in (2,3):
        examples=[build(rng,k,d) for d in (0,1,2) for _ in range(12)]
        if k==2:
            examples.append(reentry())
        for ctx in examples:
            tab=tables(ctx,k)
            depends+=int(any(probe!=tab[1][(),i] for (_,i),probe in tab[1].items()))
            for left,right in list(product(codes(k),repeat=2))+[
                    (tuple(rng.choices(range(k+3),k=rng.randrange(9))),
                     tuple(rng.choices(range(k+3),k=rng.randrange(9)))) for _ in range(90)]:
                ans=run(tab,k,left,right)
                actual=normalize(ctx,k,3,left,right)
                assert ans==actual,(k,left,right,ans,actual)
                if ans is None:
                    losses+=1
                else:
                    passes+=1
                overlap+=int(bool(set(left)&set(right)))
                tests+=1
    print(tests,'probe comparisons,',passes,'passed,',losses,'blocked,',
          depends,'contexts needing the outer list,',overlap,'with shared letters')


def join_context(b,c,d):
    return c(lam([o],lambda x:d(K(x),K(b))),
             lam([o],lambda x:d(I,K(x))))


def join(n,active,dark):
    def body(b,g,*ls):
        def first(*vs):
            return word(active[0],vs+ls,g(lam([o],lambda z:word(active[1],vs+ls,z))))
        def second(*vs):
            return word(dark,vs+ls,b)
        return join_context(b,lam([S,S],first),lam([S,S],second))
    return read_pair(n,body)


def by_parts(active,dark):
    # The markers are independent for each interval even at repeated names.
    pieces=[]

    def cut(seq):
        out=[]
        for j in seq:
            if j<2:
                out.append(j)
            else:
                if not out or out[-1]<2:
                    out.append(2+len(pieces))
                    pieces.append([])
                pieces[out[-1]-2].append(j-2)
        return out

    parts=tuple(map(cut,active)),cut(dark)
    res=join(len(pieces),*parts)
    if not res:
        return None
    left,right=[reduced(j for v in vs for j in pieces[v]) for vs in res]
    return left,tuple(j for j in right if j not in left)


def joins():
    rng=Random(211224)
    def stream(names):
        return tuple(rng.choices((0,1)+names,k=rng.randrange(1,10)))
    total=ok=shared=0
    for _ in range(1600):
        active=stream((2,3,4)),stream((2,3,4))
        dark=stream((5,6,7))
        result=join(6,active,dark)
        assert by_parts(active,dark)==result
        total+=1
        ok+=int(bool(result))
        if result:
            shared+=int(all(any(i>=3 for i in section) for section in result))
    assert join(4,((2,0),(3,1)),(4,0,5,1))==((0,2),(1,3))
    print(total,'interval joins,',ok,'accepted,',shared,'sharing a dark child across the divider')


def equations():
    gate=arrow(S,S,S,S,o)
    Y=arrow(C,C,o)
    def term(y,e,f,a,b,d,h):
        return y(lam([S,S],lambda u,v:e(a,u,b,v)),lam([S,S],lambda u,v:f(d,u,h,v)))
    x=lam([Y,gate,gate]+[S]*4,term)
    assert order(Y)==4 and order(x.ty)==5 and order(J.ty)==4
    def test(b,g,p,swap,inside,*letters):
        def endpoint(a,u,l,v):
            if inside:
                return a(u(l(v(p))))
            return a(u(g(lam([o],lambda z:l(v(z))))))
        live=lam([S]*4,endpoint)
        dark=lam([S]*4,lambda a,u,l,v:a(u(l(v(b)))))
        y=lam([C,C],lambda c,d:join_context(b,d,c) if swap else join_context(b,c,d))
        return x(y,dark if swap else live,live if swap else dark,*letters)
    cases=[]
    for swap in (False,True):
        pair=read_pair(4,lambda b,g,*ls:test(b,g,b,swap,False,*ls))
        assert pair==(((2,0),(3,1)) if swap else ((0,2),(1,3)))
        for inside in (False,True):
            row=read(lambda b,g,p:test(b,g,p,swap,inside,*([I]*4)),inside)
            check_row(row,True)
            cases.append(row)
    assert normal(pack(cases))==normal(J)
    print('two swapped order-five joins, four rows, one packed J equation')


if __name__=='__main__':
    checks()
    joins()
    equations()
