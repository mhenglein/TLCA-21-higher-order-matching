"""First-order slot joins at J. Typed beta-eta controls for promote.md."""
from collections import Counter
from itertools import product
from random import Random

from insertion import scan, tables as scan_tables
from paired import read_pair
from replay import I, J, K, S, arrow, lam, normal, o, order
from rows import C, P, PAIRS, at, callback, check_row, configs, read, subset, tables
from source import extract, reduced


def operation(r, code, b, goal):
    # 0 and 1 are the constants. For r = 0 there are no projections.
    return lam([o]*r, lambda *zs: (b, goal)[code] if code<2 else zs[code-2])


def evaluate(node, b, p, ws, vs, stack, arities):
    op = node[0]
    if op == 'var':
        return b if node[1]<0 else stack[node[1]]
    if op == 'w':
        return ws[node[1]](evaluate(node[2],b,p,ws,vs,stack,arities))
    if op == 'f':
        return vs[node[1]](*(evaluate(k,b,p,ws,vs,stack,arities) for k in node[2]))
    assert op == 'call'
    return vs[node[1]](*(lam([o]*r,lambda *xs:evaluate(k,b,p,ws,vs,stack+xs,arities))
                         for k,r in zip(node[2],arities[node[1]])))


def wrap(rng, node, width):
    for _ in range(rng.randrange(3)):
        node = ('w',rng.randrange(width),node)
    return node


def context(rng, arities, d, n=0):
    if d and (not n or rng.randrange(2)):
        i=rng.randrange(len(arities))
        return ('call',i,tuple(context(rng,arities,d-1,n+r) for r in arities[i]))
    return ('var',rng.choice([-1]+list(range(n))*3))


def body(rng, arity, depth, width):
    if not depth or rng.randrange(7)==0:
        node=('var',-1)
    else:
        i=rng.randrange(len(arity))
        node=('f',i,tuple(body(rng,arity,depth-1,width) for _ in range(arity[i])))
    return wrap(rng,node,width)


def table(arg, arity, width):
    def observe(*t):
        def run(b,p,*ws):
            vs=[operation(r,code,b,p) for r,code in zip(arity,t)]
            return evaluate(arg,b,p,ws,vs,(),None)
        w,z=extract(width,run)
        return reduced(w),z
    return {ds:observe(*ds) for ds in product(*(range(r+2) for r in arity))
            if ds.count(1)<=1}


def trace(node, arities, tabs, stats, n=0):
    if node[0]=='var':
        return (),node[1]
    _,i,args=node
    arity=arities[i]
    ds=[0]*len(arity)
    words=[]
    while True:
        base,leaf=tabs[i][tuple(ds)]
        assert leaf=='Z'
        words.append(base)
        choices=[]
        for j,x in enumerate(ds):
            if x: continue
            probe=tuple(ds[:j]+[1]+ds[j+1:])
            v,goal=tabs[i][probe]
            if goal=='H':
                assert set(v)<=set(base)
                choices.append(j)
        if not choices:
            return tuple(words),-1
        j,=choices
        stats['exposures']+=1
        stats['prior']+=any(ds)
        pieces,result=trace(args[j],arities,tabs,stats,n+arity[j])
        words.extend(pieces)
        if result<n:
            stats['older']+=0<=result
            return tuple(words),result
        ds[j]=2+result-n
        assert ds[j]<2+arity[j]


def outer():
    rng=Random(211206)
    stats=Counter()
    width=5
    for shapes in [((2,1),),((3,1),(1,0,2)),((1,1,2),(0,2),(1,))]:
        types=[arrow(*(arrow(*([o]*r+[o])) for r in ar),o) for ar in shapes]
        host=arrow(*types,o)
        assert order(host)==4 and order(arrow(host,o))==5
        for _ in range(60):
            bs=[body(rng,ar,4,width) for ar in shapes]
            tabs=[table(x,ar,width) for x,ar in zip(bs,shapes)]
            for _ in range(12):
                tree=context(rng,shapes,3)
                def whole(b,p,*ws):
                    def cb(x,ar):
                        return lam([arrow(*([o]*r+[o])) for r in ar],
                                   lambda *vs:evaluate(x,b,p,ws,vs,(),None))
                    cs=tuple(cb(x,a) for x,a in zip(bs,shapes))
                    y=lam(types,lambda *ys:evaluate(tree,b,p,ws,ys,(),shapes))
                    return y(*cs)
                written,end=extract(width,whole)
                word=reduced(written)
                pieces,z=trace(tree,shapes,tabs,stats)
                raw=sum(pieces,())
                assert end=='Z' and z==-1 and word==reduced(raw),(shapes,word,raw,end,z,tree,bs)
                stats['applications']+=1
                stats['repeated']+=len(raw)>len(word)
                stats['longest']=max(len(pieces),stats['longest'])
                stats['four_letters']+=len(word)>=4
    assert stats['prior'] and stats['older'] and stats['repeated']
    print('outer',dict(stats))


def decorated(u,b,g,p,ws,f,v):
    g0=lam([S],lambda w:ws[1](g(lam([o],lambda x:ws[4](w(ws[5](x)))))))
    f0=lam([o,o],lambda x,y:ws[2](f(x,y)))
    v0=lam([o],lambda x:ws[3](v(x)))
    return ws[0](u(b,g0,ws[1](p),f0,v0))


def checks(u,start,n):
    """One set of indispensable names at every positive child bit."""
    yes={}
    for level in range(start,2):
        for f,h in PAIRS:
            def trial(b,g,p,ws):
                win=p if level else g(I)
                return decorated(u,b,g,p,ws,operation(2,f,b,win),operation(1,h,b,win))
            if level:
                w,leaf=extract(n,lambda b,p,*ws:trial(b,lam([S],lambda _:b),p,ws))
                need=None if leaf=='Z' else set(w)
            else:
                pair=read_pair(n,lambda b,g,*ws:trial(b,g,b,ws))
                need=None if pair is None else set(pair[0]+pair[1])
            if need is not None:
                yes[at(f,h,level-start)]=need
    return yes


def accepts():
    n=6
    inside,before=tables()
    stats=Counter()
    for start,domain in enumerate([before,inside]):
        for truth,u in domain.items():
            yes=checks(u,start,n)
            assert sum(yes)==truth
            for _,expression,predicate in configs():
                def run(b,g,p,ws):
                    c=lam([P,S],lambda f,v:decorated(u,b,g,p,ws,f,v))
                    return expression(c,b,g)
                def dark(b,p,*ws):
                    return run(b,lam([S],lambda _:b),b,ws)
                word,end=extract(n,dark)
                assert end=='Z'
                if start:
                    w,goal=extract(n,lambda b,p,*ws:run(b,lam([S],lambda _:b),p,ws))
                    assert word==w
                    needed=set(word) if goal=='H' else None
                    # The before predicate treats g as live. Derive inside
                    # positives here using a separate closed application test.
                    def pred(t):
                        def go(b,g,p):
                            return expression(callback(inside[t],b,lam([S],lambda _:b),p),
                                              b,lam([S],lambda _:b))
                        return normal(read(go,1))==normal(read(lambda b,g,p:p,1))
                    values={t:pred(t) for t in inside}
                else:
                    pair=read_pair(n,lambda b,g,*ws:run(b,g,b,ws))
                    if pair is not None:
                        assert pair[0]==reduced(word)
                    needed=None if pair is None else set(pair[0]+pair[1])
                    values={t:bool(predicate(t)) for t in before}
                check_row(read(lambda b,g,p:run(b,g,p,[I]*n),start),needed is not None)
                assert (needed is not None)==values[truth]
                stats['parent']+=1
                if needed is None:
                    continue
                sufficient=sum(m for m,names in yes.items() if names<=needed)
                assert sufficient in domain
                assert all(ok for t,ok in values.items() if subset(sufficient,t))
                found=set(word).union(*(names for m,names in yes.items() if sufficient&m))
                assert found==needed
                stats['inside' if start else 'before']+=1
                stats['needs_inner']+=bool(needed-set(word))
                stats['removed_positive']+=sufficient!=truth
                for bits in product((0,1),repeat=n):
                    keep={j for j,x in enumerate(bits) if x}
                    tested=sum(m for m,names in yes.items() if names<=keep)
                    assert tested in domain
                    assert values[tested]==(needed<=keep)
                    stats['masks']+=1
    assert stats['needs_inner'] and stats['removed_positive']
    print('active',dict(stats))


def pieces():
    stats=Counter()
    rng=Random(915)
    def run(tab,parts):
        word=()
        extra,out=tab[word]
        issued=set(extra)
        display=[tuple(('w',j) for j in extra)]
        for part in parts:
            piece=[]
            for kind,x in part:
                if out!='I':
                    break
                if kind=='x':
                    piece.append((kind,x))
                elif x not in word:
                    word+=(x,)
                    fresh,out=tab[word]
                    piece.extend(('w',j) for j in fresh if j not in issued)
                    issued.update(fresh)
            display.append(reduced(piece))
        return display,out
    for tab in scan_tables().values():
        if tab[()][1]!='I':
            continue
        for _ in range(250):
            keys=[tuple(rng.sample(range(9),rng.randrange(10))) for _ in range(4)]
            choices=[rng.choice([('v',0),('v',1),('x',j)]) for j in range(9)]
            parts=[tuple(choices[i] for i in rng.choice(keys)) for _ in range(6)]
            display,out=run(tab,parts)
            flat=sum(parts,())
            result=reduced(sum(display,()))
            assert (result,out)==scan(tab,flat,'I')
            stats['steps']+=1
            stats['stopped']+=out!='I'
            # Omitting a suffix of parts preserves the earlier outputs.
            for i in range(len(parts)):
                prefix,end=run(tab,parts[:i])
                assert prefix==display[:i+1]
                if end!='I':
                    assert end==out and not any(display[i+1:])
                stats['prefix']+=1
    print('pieces',dict(stats))


def controls():
    # f is unary and z is an older letter. Claim z p on f=Kp.
    # This is a valid lower bound for the actual body f b. But f=Z
    # misses even with z=Kp. Inserting z without the dark check is wrong.
    def bare(b,p,z):
        return K(b)(b)
    def one(b,p,z):
        return K(p)(b)
    assert extract(1,bare)==((),'Z') and extract(1,one)==((),'H')
    claim,leaf=extract(1,lambda b,p,z:z(p))
    assert leaf=='H' and not set(claim)<=set(extract(1,bare)[0])
    for m in range(3):
        check_row(read(lambda b,g,p:one(b,p,operation(1,m,b,p)),1),True)
        check_row(read(lambda b,g,p:operation(1,m,b,p)(p),1),m!=0)
    check_row(read(lambda b,g,p:bare(b,p,K(p)),1),False)
    check_row(read(lambda b,g,p:K(p)(b),1),True)
    assert order(C)==3 and order(J.ty)==4
    print('dark support control rejected')


if __name__=='__main__':
    outer()
    accepts()
    pieces()
    controls()
