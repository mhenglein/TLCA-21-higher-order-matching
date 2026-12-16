"""Typed trade-offs and finite tests of the scheduling lemma in loops.md."""
from itertools import product
from random import Random

from copies import witness
from insertion import observe
from joint import C
from latest import execute as execute_five, expected, obstruction
from replay import I, J, K, S, lam, normal, order, pack
from rows import check_row, read
from source import codes, word
from turns import Y


def supply(pin):
    return lam([S,S,S,C],lambda a,f,w,c: c(f,K(a(w(pin)))))


def execute(x,t,b,z,values,g=None,pin=None):
    if t!='h':
        return execute_five(x,t,b,z,values,g,pin)
    e=lam([S,S],lambda k,m:k(m(z)))
    return x(supply(b if pin is None else pin),e,*values)


def typed():
    obstruction()
    assert order(C)==3 and order(Y)==4 and order(J.ty)==4
    for rho,ls in zip(codes(2),['','f','aw','faw','aw']):
        for live in [True,False]:
            vs,end=observe(3,lambda b,p,z,a,f,w: supply(p if live else b)(
                a,f,w,lam([S,S],lambda *xs:word(rho,xs,z))))
            assert ''.join('afw'[j] for j in vs)==ls
            assert end==('I' if 1 not in rho else 'H' if live else 'Z')
    count=reads=closed=packed=conflicts=0
    for n in range(1,6):
        for prev in product([None],*(range(i) for i in range(1,n))):
            hs=[]
            ss=[]
            for parent in range(n):
                ps=prev+(parent,)
                x=witness(ps,set())
                assert order(x.ty)==5
                want=expected(n,ps)
                h=[]
                for j in range(n+1):
                    h.append(2*j)
                    h.extend(2*i-1 for i in range(j+1,n+1) if ps[i]==j)
                h.append(2*n+1)
                want['h']=(tuple(h),'Z')
                for t,ans in want.items():
                    got=observe(2*n+2,lambda b,p,z,*vs:execute(x,t,b,z,vs))
                    assert got==ans,(ps,t,got,ans)
                    if t=='h':
                        hs.append(got[0].index(2*n-1))
                    if t=='s':
                        ss.append(got[0].index(2*n-1))
                    reads+=1
                count+=1
                if n<=3 or parent==n-1 or parent==0:
                    rows=[]
                    for t in 'dthslr':
                        row=read(lambda b,g,p:execute(x,t,b,p if t in 'slr' else b,
                                 [I]*(2*n+2),g,p),t!='d')
                        check_row(row,True)
                        rows.append(row)
                    assert normal(pack(rows))==normal(J)
                    closed+=len(rows)
                    packed+=1
            if n>1:
                assert all(a<b for a,b in zip(hs,hs[1:]))
                assert all(a>b for a,b in zip(ss,ss[1:]))
                assert (max(hs),max(ss)) not in zip(hs,ss)
                conflicts+=1
    print('10 extra probes,',count,'typed terms,',reads,'open readings,',
          conflicts,'families without a joint maximum,',closed,
          'closed rows,',packed,'packed equations')


def schedule(rng,depth,m):
    """Finite symbolic order. Negative integers are cuts, never activations."""
    from runs import EDGES, through
    plan=[]
    edge={}
    group={}
    demands=[]
    cuts=[]

    def cut_before(right):
        cuts.append(-1-len(cuts))
        plan.insert(plan.index(right) if right is not None else len(plan),cuts[-1])
        return cuts[-1]

    def fresh(e,right=None,cut=None):
        t=len(edge)
        edge[t]=e
        group[t]=cut
        plan.insert(plan.index(right) if right is not None else len(plan),t)
        return t

    def extend(visible,right,cut):
        # Insert auxiliary key(s) anywhere in a witness of the P comparison.
        xs=list(visible)
        for _ in range(rng.randrange(1,3)):
            i=rng.randrange(len(xs)+1)
            at=xs[i] if i<len(xs) else right
            xs.insert(i,fresh(rng.randrange(len(EDGES)),at,cut))
        return xs

    def demand(u,v,U,V,d):
        # The point has a primary reading in each direction at u and v.
        # Its other readings use earlier records in each direction.
        # Expand each of its two shadows on a smaller derivation.
        assert edge[u]==edge[v]
        b=group[v]
        xs=extend(U,u,None)
        c=cut_before(u)
        ys=[fresh(edge[x],u,c) for x in xs]
        y_for_x=dict(zip(xs,ys))
        zs=extend(V,v,b)
        ws=[fresh(edge[z],b) for z in zs]
        w_for_z=dict(zip(zs,ws))
        demands.append((u,v,U,V,[y_for_x[x] for x in U],[w_for_z[z] for z in V]))
        if d:
            demand(xs[-1],ys[-1],xs[:-1],ys[:-1],d-1)
            demand(ws[-1],zs[-1],ws[:-1],zs[:-1],d-1)

    keys=[rng.randrange(len(EDGES)) for _ in range(9)]
    plus=[fresh(e) for e in keys]
    cut=cut_before(None)
    minus=[fresh(e,cut=cut) for e in keys]
    for j in range(m):
        i=8 if j<2 else rng.randrange(4,9)
        a=rng.choice([h for h in range(4,9) if keys[h]==keys[i]])
        U=sorted(rng.sample(plus[:i],rng.randrange(2,5)))
        V=sorted(rng.sample(minus[:a],rng.randrange(2,5)))
        demand(plus[i],minus[a],U,V,depth)

    # One insertion per requested timestamp. A fixed enabling prefix for
    # its colour is placed either immediately before it or at its cut.
    blocks={t:[] for t in plan}
    for t,e in edge.items():
        at=group[t] if group[t] is not None else t
        blocks[at].append((t,[(e+2*i)%len(EDGES) for i in range(4)]))
    word=[]
    activate={}
    earlier={}
    for t in plan:
        for later,block in blocks[t]:
            earlier[later]=list(range(len(word),len(word)+len(block)))
            word+=block
        if t>=0:
            activate[t]=len(word)
            word.append(edge[t])
    joined,f=through(word,0,2)
    time={t:f[i] for t,i in activate.items()}
    macro={t:[f[i] for i in js] for t,js in earlier.items()}

    # Read the actual path. Check the recovered orders and all minima
    # numerically, including two simultaneous choices for one earlier record.
    vertex=checked=0
    for i in joined:
        a,b=EDGES[i]
        assert a==vertex
        vertex=b
    assert vertex==2
    assert len(set(time.values()))==len(time)==len(edge)
    assert all(joined[time[t]]==edge[t] and max(macro[t])<time[t] for t in edge)
    assert [time[i] for i in plus+minus]==sorted(time[i] for i in plus+minus)
    for u,v,U,V,Y,W in demands:
        assert time[u]<time[v] and edge[u]==edge[v]
        assert all(time[i]<time[u] and group[i] is None for i in U)
        assert all(time[j]<time[v] and group[j]==group[v] for j in V)
        assert all(time[j]<time[u] and group[j]!=group[v] for j in Y)
        assert all(time[i]<time[v] and group[i] is None for i in W)
        # Positive means forward. At a negative reading negate the time.
        # Take the minimum over both activations and both shadows.
        for sign,visible,hidden in ((1,U,W),(-1,V,Y)):
            for x,h in zip(visible,hidden):
                assert sign*time[x]<sign*time[h]
                for p in macro[u]:
                    for q in macro[v]:
                        assert min(sign*t for t in (time[x],time[h],p,q))==sign*time[x]
                        checked+=1
        # Primary ties, and additional readings of the pair at the event.
        assert min(time[u],time[v])==time[u] and min(-time[u],-time[v])==-time[v]
    return len(joined),len(demands),len(demands)*2-len({t for u,v,*_ in demands
                                                          for t in (u,v)}),checked


def joint():
    rng=Random(211217)
    runs=path=requests=shared=checks=0
    for d in range(5):
        for m in range(2,7):
            for _ in range(15):
                steps,k,repeat,tests=schedule(rng,d,m)
                path+=steps
                requests+=k
                shared+=repeat
                checks+=tests
                runs+=1
    assert shared>0
    print(runs,'schedules,',path,'edges incl. connectors,',requests,
          'two-copy demands,',shared,'repeated activation keys,',checks,
          'checks of earlier positions')


if __name__=='__main__':
    typed()
    joint()
