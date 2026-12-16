"""Local controls for ray.md. No search cutoff or external packages."""
from collections import Counter
from itertools import product

from merge import m
from replay import I, J, K, S, arrow, lam, o, order
from rows import ALL, C, P, PAIRS, Y, at, callback, check_row, left, read, right, subset, tables

# A tree is 0,1 or a slot number with a tuple of branches.
def node(i,*xs):
    return i,xs


def value(tree,x):
    while isinstance(tree,tuple):
        i,branches=tree
        if x[i]<2:
            return x[i]
        tree=branches[x[i]-2]
    return tree


def family():
    small=[0,1,node(1,0),node(1,1)]
    f=[node(0,a,b) for a,b in product(small,repeat=2)]
    h=[node(1,a) for a in [0,1]+[node(0,*v) for v in product((0,1),repeat=2)]]
    return [0,1]+f,[0,1]+h


def mask(tree,space):
    return sum(1<<i for i,x in enumerate(space) if value(tree,x))


def closure(first,pin):
    """Project possible supplies on one first-slot group, with one free label."""
    cases=(list(product(range(4),repeat=2)) if first else
           [(i,i) for i in (0,1)]+list(product((2,3),repeat=2)))
    # Before binding X=2, constants b,p are 0,1. Binding to a
    # parameter of the current slot sends X to 3 (or 4).
    known={(x,)*len(cases) for x in ((0,1,2) if pin else (0,2))}

    def call(q,r,t):
        if first:
            if r<3:
                return r
            a=q[r-3]
            if a<2:
                return a
            return t if t<3 else a-2
        if t<3:
            return t
        if q[0]<2:
            return q[0]
        return r if r<3 else q[r-3]-2

    while True:
        n=len(known)
        for x,y in product(tuple(known),repeat=2):
            for a in ([2,3,4] if 2 in x else [2]):
                for b in ([2,3] if 2 in y else [2]):
                    known.add(tuple(call(q,a if r==2 else r,b if t==2 else t)
                                    for q,r,t in zip(cases,x,y)))
        if n==len(known):
            return {v for v in known if 2 not in v}


def profiles(pin):
    # Read one expression on any of the 24 callback tables. When
    # typed, also apply the corresponding lambda terms independently.
    inc,_=tables()
    groups=family()
    fs,hs=[[mask(t,PAIRS) for t in group[2:]] for group in groups]
    assert len(fs)==len(set(fs))==16 and len(hs)==len(set(hs))==6
    assert set(fs+hs+[0,ALL])==set(inc)
    ends=[0,1] if pin else [0]
    fcodes=[(i,) for i in ends]
    for j in (2,3):
        fcodes.extend((j,v) for v in ends+[2])
        fcodes.extend((j,5-j,v) for v in ends+[2,3])
    hcodes=[(i,) for i in ends]+[(j,2) for j in ends+[2,3]]

    def evalcode(t,k):
        if len(k)==1:
            return k[0]
        j,v=k[:2]
        if len(k)==3:
            low=int(bool(t&at(v,0 if k[2]==3 else k[2])))
            high=int(bool(t&at(v,1 if k[2]==3 else k[2])))
            assert low<=high
            v=low if low==high else 2
        return int(bool(t&at(j,v)))

    def typed(c,b,p,k):
        if len(k)==1:
            return [b,p][k[0]]
        fv=[K(K(b)),K(K(p)),left,right]
        hv=[K(b),K(p),I]
        if len(k)==2:
            return c(fv[k[0]],hv[k[1]])
        return c(fv[k[0]],lam([o],lambda z:c(fv[k[1]],(hv+[K(z)])[k[2]])))

    for a,codes,ts in [(True,fcodes,fs),(False,hcodes,hs)]:
        assert {tuple(evalcode(t,k) for t in ts) for k in codes}==closure(a,pin)

    got=set()
    count=0
    for f,h in product(fcodes,hcodes):
        y={}
        for t,u in inc.items():
            i,j=evalcode(t,f),evalcode(t,h)
            y[t]=int(bool(t&at(i,j)))
            def term(b,g,p):
                c=callback(u,b,g,p)
                def supply(w):
                    return w(K(K(typed(w,b,p,f))),K(typed(w,b,p,h)))
                return lam([C],supply)(c)
            check_row(read(term,1),bool(y[t]))
            count+=1
        assert tuple(y[t] for t in inc) not in got
        got.add(tuple(y[t] for t in inc))
        yield y.__getitem__
    assert len(got)==(96 if pin else 44)
    print('productive, pin',pin,len(got),'typed',count)


def branch(path,end,widths,off):
    for i,j in reversed(path):
        end=node(i,*(end if k==j else off for k in range(2,2+widths[i])))
    return end


def path_tests(path,last,widths):
    # last=None means terminal p. Otherwise the ending slot has all b children.
    a=[0]*len(widths)
    out=[]
    for i,j in path:
        for k in range(1,widths[i]+2):
            if k!=j:
                a[i]=k
                out.append(tuple(a))
        a[i]=j
    if last is not None:
        a[last]=1
    out.append(tuple(a))
    return out


def ray(group,y,widths,space):
    path=[]
    if y(0):
        return path,None,[]
    curr=list(group)
    while True:
        for z in (0,1):
            assert y(mask(branch(path,z,widths,1),space))==z
        assert 0 not in curr
        active=[v for v in curr if v!=1]
        if not active:
            last=None
            break
        last=active[0][0]
        assert all(i==last for i,xs in active)
        r=widths[last]
        holes=list(product((0,1),repeat=r))
        probe=[y(mask(branch(path,node(last,*z),widths,1),space)) for z in holes]
        if all(probe):
            break
        j=next(k for k in range(r) if probe==[z[k] for z in holes])
        path.append((last,j+2))
        assert len(path)==len(dict(path))
        curr=[xs[j] for _,xs in active]
    return path,last,path_tests(path,last,widths)


def folded(a,b,d):
    def slot(i,x,z):
        v=m(x,z)
        return 0 if v>=2 and v!=d.get(i) else v
    return tuple(slot(i,x,z) for i,(x,z) in enumerate(zip(a,b)))


def check(group,y,universe,widths,space,stats):
    active=[t for t in group if y(mask(t,space))]
    if not active:
        return
    path,last,V=ray(active,y,widths,space)
    d=dict(path)
    def sufficient(vectors):
        lower=sum(1<<space.index(a) for a in vectors)
        assert all(y(t) for t in universe if subset(lower,t))

    stats['end' if last is None else 'slot']+=1
    sufficient(V)
    for a,t in product(V,active):
        tests=[]
        for b in space:
            z=folded(a,b,d)
            assert all(k<2 or k==d[i] for i,k in enumerate(z))
            if value(t,z):
                tests.append(b)
            stats['pairs']+=1
        sufficient(tests)
        stats['reuse']+=1


def extended():
    # Three arities including a ground slot. Check sufficiency on
    # the entire denotable callback algebra for this example.
    widths=(3,1,0)
    space=list(product(*(range(s+2) for s in widths)))
    # Enumerate only reduced paths, removing the slot just read.
    def build(available):
        yield 0
        yield 1
        for i in available:
            children=build(tuple(j for j in available if j!=i))
            for xs in product(tuple(children),repeat=widths[i]):
                yield node(i,*xs)
    terms={mask(t,space):t for t in build(tuple(range(len(widths))))}
    group=[node(0,*v) for v in product((0,1,node(1,0),node(1,1),
                                        node(1,node(2))),repeat=3)]
    def table(t,*v):
        return (t>>space.index(v))&1
    # A re-entry under a unary and one through a ground slot.
    stats=Counter()
    for a,b in product(range(2,5),repeat=2):
        def y(t):
            low=table(t,b,0,0)
            high=table(t,b,1,0)
            j=low if low==high else 2
            return table(t,a,j,table(t,b,2,1))
        check(group,y,terms,widths,space,stats)
    print('larger algebra',len(terms),dict(stats))


def lowered(t):
    # Extract the path tests from a before table and a winning delta.
    from aligned import aligned
    for delta in PAIRS:
        if 1 in delta or not t&at(*delta):
            continue
        shifts=[a for a in PAIRS if aligned(a,delta) and t&at(*a,1)]
        yield delta,shifts,at(*delta)|sum(at(*a,1) for a in shifts)


def typed():
    from replay import normal,pack
    inside,before=tables()
    # A single term with the extra application and explicit unary interface.
    def witness(y,c,p):
        def save(F,H):
            def fresh(f,h):
                def use(a,b,v):
                    return c(lam([o,o],lambda u,w:F(a(u),b(w))),lam([o],lambda z:H(v(z))))
                return lam([S,S,S],use)(lam([o],lambda z:f(z,p)),lam([o],lambda z:f(p,z)),h)
            return y(lam([P,S],fresh))
        return y(lam([P,S],save))
    W=lam([Y,C,o],witness)
    assert order(W.ty)==5 and order(J.ty)==4
    supply=[
        lambda c,b:c(left,K(b)),
        lambda c,b:c(K(K(b)),K(c(right,I))),
        lambda c,b:c(right,K(b)),
        lambda c,b:c(K(K(b)),I),
        lambda c,b:c(right,lam([o],lambda z:c(left,K(z)))),
        lambda c,b:c(left,K(c(right,K(b)))),
    ]
    def check(j,t):
        if j<4:
            return bool(t&at(*[(2,0),(0,int(bool(t&at(3,2)))),(3,0),(0,2)][j]))
        if j==4:
            h=1 if t&at(2,0) else 2 if t&at(2,1,1) else 0
            return bool(t&at(3,h))
        return bool(t&at(2,int(bool(t&at(3,0)))))
    stats=Counter()
    for j in range(len(supply)):
        win={t for t in before if check(j,t)}
        nbad=0
        for t,u in before.items():
            def term(b,g,p):
                return supply[j](callback(u,b,g,p),b)
            check_row(read(term,0),t in win)
            stats['before']+=1
            if t not in win:
                continue
            choices=[(d,s) for d,s,w in lowered(t)
                     if all(r in win for r in before if subset(w,r))]
            if not choices:
                nbad+=1
                continue
            check_row(read(lambda b,g,p:W(lam([C],lambda c:supply[j](c,b)),
                                          callback(u,b,g,p),b),0),True)
            stats['doubled']+=1
        assert bool(nbad)==(j>=4),(j,nbad)
        stats['outside']+=nbad

    # The example at the end of section 7.
    counter=lam([Y,C],lambda y,c:y(c))
    def force(b,g,p):
        return lam([P,S],lambda f,h:f(h(b),g(I)))
    check_row(read(lambda b,g,p:counter(lam([C],lambda c:supply[5](c,b)),
                                      force(b,g,p)),0),True)
    target=at(1,0)|at(1,1)|at(1,2)|at(2,1)|at(3,0)|at(3,1)|at(3,2)
    target|=sum(at(*a,1) for a in PAIRS if a[0]==1 or a==(2,1))
    assert target in before and check(5,target)
    for d,s,w in lowered(target):
        assert any(not check(5,r) and subset(w,r) for r in before)
    others=sum(at(*a,1) for a in PAIRS if a!=(2,1) and target&at(*a,1))
    assert any(not check(5,r) and subset(others|at(3,0)|at(3,2),r) for r in before)

    def entry(j,b,g,p):
        values=[lambda f,h:g(lam([o],lambda x:f(x,b))),
                lambda f,h:h(g(lam([o],lambda x:f(b,x)))),
                lambda f,h:g(lam([o],lambda x:f(b,x))),
                lambda f,h:g(h),
                lambda f,h:f(b,p),
                lambda f,h:f(h(b),h(p)),
                lambda f,h:h(f(b,p))]
        return W(lam([C],lambda c:supply[min(j,4)](c,b)),lam([P,S],values[j]),p)
    tests=[read(lambda b,g,p:entry(j,b,g,p),int(j>=4)) for j in range(7)]
    for row in tests:
        check_row(row,True)
    assert normal(pack(tests))==normal(J)
    print('typed',dict(stats),'and',len(tests),'packed')


if __name__=='__main__':
    stats=Counter()
    for use_pin in (False,True):
        for y in profiles(use_pin):
            for c in family():
                check(c,y,tables()[0],(2,1),PAIRS,stats)
    print('binary and unary',dict(stats))
    extended()
    typed()
