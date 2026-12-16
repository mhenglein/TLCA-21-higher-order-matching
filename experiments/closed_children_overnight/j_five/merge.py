"""Local controls for merge.md. Python 3.9, no dependencies."""
from collections import Counter
from itertools import product

from aligned import aligned, high, unary
from colours import guarded
from replay import G, I, J, K, S, arrow, lam, normal, o, order, pack
from rows import ALL, C, PAIRS, P, Y, at, callback, check_row, left, read, right, subset, tables
from silent import receiver, supply


def m(a,b):
    if a<2:
        return a
    return b if b<2 or a==b else 1


def combine(a,b):
    return tuple(m(x,y) for x,y in zip(a,b))


def closure(data,arities,seeds):
    triples=set(seeds)
    while True:
        n=len(triples)
        for s,t in zip(arities,data):
            for branches in product(tuple(triples),repeat=s):
                triples.add(tuple(x if x<2 else branches[x-2][i]
                                  for i,x in enumerate(t)))
        if n==len(triples):
            return triples


def paths():
    stats=Counter()
    for s in range(1,6):
        for a,b in product(range(2+s),repeat=2):
            for xs in product((0,1),repeat=s):
                answer=m(a,b)
                assert guarded(b,a,2,xs,1)==(answer if answer<2 else xs[answer-2])
                stats['operation']+=1
    for ar in [(2,1),(2,2,1),(3,1,0)]:
        states=list(product(*(range(2+s) for s in ar)))
        for a,b in product(states,repeat=2):
            data=list(zip(a,b,combine(a,b)))
            got=closure(data,ar,[(0,0,0),(1,1,1)])
            assert (1,1,0) not in got
            stats['inside']+=1
            if 1 in a:
                continue
            # All initial segments are old slots. Unaries and ground
            # positions can choose the second column everywhere.
            for cut in range(len(ar)):
                if not aligned(a[:cut],b[:cut]):
                    continue
                use=[(x,y,y if i<cut or ar[i]<=1 else z)
                     for i,(x,y,z) in enumerate(data)]
                assert (1,1,0) not in closure(use,ar,[(0,0,0),(1,0,0)])
                stats['origin']+=1
                stats['switch']+=not aligned(a,b)
    print('paths',dict(stats))


def examples():
    def success(i,t):
        if i==0:
            return bool(t&at(2,0))
        if i==2:
            return bool(t&at(3,0))
        return bool(t&at(0,int(bool(t&at(3,2)))))

    inside,before=tables()
    stats=Counter()
    rows=[]
    for i in range(3):
        def y(b,g):
            return supply(i,b,g) if i!=2 else lam([C],lambda c:c(right,K(b)))

        def e(b,g):
            if i!=2:
                return callback(lambda *args:receiver(i,*args),b,g,b)
            return lam([P,S],lambda f,h:g(lam([o],lambda x:f(b,x))))

        for level,ts in enumerate((before,inside)):
            for t,rep in ts.items():
                test=read(lambda b,g,p:y(b,g)(callback(rep,b,g,p)),level)
                check_row(test,success(i,t))
                stats['tables']+=1
        truth=0
        for level in (0,1):
            for f,h in PAIRS:
                def call(b,g,p):
                    hit=p if level else g(I)
                    return e(b,g)(high(f,b,hit),unary(h,b,hit))
                q=read(call,level)
                ok=normal(q)==normal(read(lambda b,g,p:g(I),0))
                check_row(q,ok)
                stats['receiver']+=1
                truth|=at(f,h,level)*int(ok)
        assert truth in before and success(i,truth)
        choices=[None]+[x for x in PAIRS if 1 not in x and truth&at(*x)]
        moves=[]
        for choice in choices:
            lower=(truth&~ALL)|(at(*choice) if choice else 0)
            if all(success(i,t) for t in before if subset(lower,t)):
                moves.append(choice)
        assert moves==[[(2,0)],[(3,2)],[(3,0)]][i]
        t=lam([Y,C],lambda y,e:y(e))
        assert order(t.ty)==5 and order(J.ty)==4
        q=read(lambda b,g,p:t(y(b,g),e(b,g)),0)
        check_row(q,True)
        rows.append(q)
    assert normal(pack(rows))==normal(J)
    # Explicit lower witnesses for the two mandatory inside tests.
    masks=[]
    for expr in (lambda f,h,b,p:h(f(b,p)),
                 lambda f,h,b,p:f(h(b),h(p)),
                 lambda f,h,b,p:h(f(b,b))):
        t=0
        for f,h in PAIRS:
            q=read(lambda b,g,p:expr(high(f,b,p),unary(h,b,p),b,p),1)
            ok=normal(q)==normal(rows[0])
            check_row(q,ok)
            stats['forced']+=1
            t|=at(f,h)*int(ok)
        assert t in inside
        masks.append(t)
    main,alt1,alt2=masks
    assert success(1,main) and not success(1,alt1) and not success(1,alt2)
    assert main&~alt1==at(0,1) and main&~alt2==at(3,2)
    # Ground tests for the two relations used in the impossibility.
    rel=lambda x,y:x==0 or y==0 or x==y
    assert [u for u in range(3) if rel(1,u) and rel(2,u)]==[0]
    assert rel(0,1) and rel(0,2) and not rel(1,2)
    for x,y in product([(0,0),(0,1),(1,0),(1,1),(0,2),(2,0),(2,2)],repeat=2):
        assert rel(0,x[1]) and rel(0,y[1])
        assert rel(y[0],y[1])
    print('examples',dict(stats),len(rows),'rows and one packed equation')


def chain_vectors():
    quiet=[p for p in PAIRS if 1 not in p]

    def grow(w,stages,left):
        if not left:
            yield stages+[w]
            return
        for ctrl in [(0,),(1,),(0,1)]:
            if any(w[j] for j in ctrl):
                continue
            v=tuple(1 if j in ctrl else u for j,u in enumerate(w))
            for nxt in quiet:
                if all(not a or a==b for a,b in zip(w,nxt)):
                    yield from grow(nxt,stages+[(w,v)],left-1)
    for k in range(3):
        for w in quiet:
            yield from grow(w,[],k)


def chains():
    inside,before=tables()
    stats=Counter()
    for seq in chain_vectors():
        earlier=seq[:-1]
        last=seq[-1]
        tests=[v for w,v in earlier]+[last]
        stats['chains']+=1
        for a,b in product(tests,repeat=2):
            assert aligned(a,b)
        for level,ts in [(1,inside),(0,before)]:
            wins=[]
            for t,rep in ts.items():
                def trial(b,g,p):
                    cb=callback(rep,b,g,p)
                    u=cb(high(last[0],b,p),unary(last[1],b,p))
                    for w,v in reversed(earlier):
                        u=cb(high(v[0],b,u),unary(v[1],b,u))
                    return u
                yes=bool(t&at(*last))
                for w,v in reversed(earlier):
                    yes=bool(t&at(*(v if yes else w)))
                check_row(read(trial,level),yes)
                stats['typed']+=1
                if level:
                    assert yes==all(t&at(*x) for x in tests)
                    if yes:
                        for a,b in product(tests,repeat=2):
                            assert t&at(*combine(a,b))
                            stats['pairs']+=1
                if not yes:
                    continue
                wins.append(t)
                if level:
                    continue
                must=0
                for w,v in earlier:
                    if t&at(*w):
                        must|=at(*w)
                        break
                    must|=at(*v,1)
                else:
                    must|=at(*last)
                assert subset(must,t)
                for beta in tests:
                    if must&at(*beta,1):
                        delta=next(z for z in PAIRS if must&at(*z))
                        assert t&at(*combine(delta,beta),1)
                stats['moves']+=1
            if not level:
                # Replay sufficiency against all before values.
                for t in wins:
                    must=0
                    for w,v in earlier:
                        if t&at(*w):
                            must|=at(*w)
                            break
                        must|=at(*v,1)
                    else:
                        must|=at(*last)
                    assert all(u in wins for u in before if subset(must,u))
    print('chains',dict(stats))


def extra():
    # v is left unchanged and h is constantly missed in both blocks.
    inc,_=tables()
    def accepts(t):
        inner=1 if t&at(3,0) else 2 if t&at(3,1) else 0
        return bool(t&at(2,inner))

    stats=Counter()
    for t,u in inc.items():
        def term(b,g,p):
            c=callback(u,b,g,p)
            return c(left,lam([o],lambda z:c(right,K(z))))
        check_row(read(term,1),accepts(t))
        if not accepts(t):
            continue
        stats['hits']+=1
        mask=0
        for b,v in PAIRS:
            if b<2 or not t&at(b,v):
                continue
            mask|=at(b,v)
            for a,h in PAIRS:
                if a<2:
                    continue
                assert t&at(m(a,b),v)
                stats['partial']+=1
        assert all(accepts(r) for r in inc if subset(mask,r))
    # Without the partial choice, the first callback forces (L,Z).
    # This is not safe for the second callback.
    x=next(t for t in inc if all(bool(t&at(f,v))==(f in (1,2)) for f,v in PAIRS))
    y=next(t for t in inc if all(bool(t&at(f,v))==(
        f==1 or f==2 and v!=0 or f==3 and v==1) for f,v in PAIRS))
    assert accepts(x) and accepts(y)
    assert any(not accepts(r) and subset(x^at(2,0),r) for r in inc)
    combined=sum(at(*b) for b in PAIRS if y&at(*b) and y&at(*combine((2,0),b)))
    assert any(not accepts(r) and subset(combined,r) for r in inc)
    print('extra',dict(stats),'full edit fails')


def mixed():
    # Arity 3 then 2 restart, the last unary must transmit under g.
    tern=arrow(o,o,o,o)
    fun=arrow(tern,P,S,o,o)
    glob=arrow(fun,o)
    term=lam([glob,fun],lambda y,c:y(c))
    assert order(term.ty)==5
    count=0
    for i,j,a,d in product(range(3),range(2),range(3),range(2)):
        def row(b,g,p):
            choice=lam([o]*3,lambda *z:z[i])
            def supply(c):
                last=c(choice,[left,right][j],I,b)
                second=c(choice,K(K(last)),K(b),b)
                return c(K(K(K(second))),K(K(b)),K(b),b)
            def cb(f,h,v,z):
                inside=h(*[g(v) if t==d else z for t in range(2)])
                return f(*[inside if t==a else z for t in range(3)])
            return term(lam([fun],supply),lam([tern,P,S,o],cb))
        check_row(read(row,0),i==a and j==d)
        count+=1
    print('mixed',count,'typed tests')


if __name__=='__main__':
    paths()
    examples()
    chains()
    extra()
    mixed()
