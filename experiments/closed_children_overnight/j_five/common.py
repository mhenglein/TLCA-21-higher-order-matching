"""Interleave a stopping comparison and a passing one with opposite orders."""
from itertools import permutations, product
from random import Random

from insertion import observe
from joint import C
from latest import supply as standard
from lists import comp
from loops import supply as extra
from replay import I, J, S, lam, normal, o, order, pack
from restore import Y as Z, supply as switch
from rows import check_row, read
from turns import Y


def term(parent,external):
    n=len(parent)-1
    assert parent[0] is None
    assert all(0<=parent[i]<i for i in range(1,n+1))
    assert sorted(external)==list(range(1,n+1))

    def root(y,z,e,*values):
        def lower(i,mark,pending,aux):
            prev=[pending[j] for j in range(i+1,n+1) if parent[j]==i]
            if i==0:
                return e(comp([values[0]]+prev+[aux[k] for k in external]),mark)
            f,p,q=values[3*i-2:3*i+1]
            return z(comp([p]+prev),q,lam([S,S],lambda left,right:
                     y(right,f,mark,lam([S,S],lambda u,v:lower(i-1,v,
                       {**pending,i:u},{**aux,i:left})))))
        return lower(n,values[-1],{},{})

    return lam([Y,Z,C]+[S]*(3*n+2),root)


def run(x,t,b,resume,values,g=None,pin=None):
    def enter(k,m):
        if t=='d':
            return g(lam([o],lambda p:k(m(p))))
        if t in 'rl':
            return k(resume)
        return m(k(resume)) if t=='s' else k(m(resume))
    a=b if pin is None else pin
    yt=extra(a) if t=='h' else standard(t,b,a)
    zt=switch('t' if t in 'dth' else t)
    return x(yt,zt,lam([S,S],enter),*values)


def expect(parent,external):
    n=len(parent)-1
    last=3*n+1
    children={i:[3*j-2 for j in range(1,n+1) if parent[j]==i]
              for i in range(n+1)}
    t=list(range(last+1))
    h=[0]+children[0]
    s=[last]
    l=[0]
    r=[0]+children[0]
    for i in range(1,n+1):
        h.extend([3*i-1]+children[i]+[3*i])
    for i in reversed(range(1,n+1)):
        s.extend([3*i,3*i-1]+children[i])
    for i in external:
        r.extend([3*i-1]+children[i])
        l.append(3*i)
    return dict(t=(tuple(t),'Z'),h=(tuple(h+[last]),'Z'),
                s=(tuple(s+[0]+children[0]),'I'),r=(tuple(r),'I'),l=(tuple(l),'I'))


def route_tests():
    """One track of the projection induction, allowing three ordered centres.

    Value 0 suppresses a region, 1 hides only the mark, 2 shows it.
    A last region may be clipped. A name can also have offers from other
    centres on other readers. Check each such possible liability separately.
    """
    absent=(99,99)
    checks=extras=dropped=rescued=0
    # 0 ordinary, 1 old left, 2 incoming B, 3..6 emitted at the mark,
    # 7 incoming H (activation at its front), 8 old right, 9 initial H.
    for n in range(1,4):
        for clipped in (True,False):
            end=n-1 if clipped else None
            for e in range(n):
                for x in range(5 if e==end else 10):
                    if x==5:  # hidden version of w, never a first-emission origin
                        continue
                    site=x in (3,4,6)

                    def image(mode):
                        if x==0:
                            return e,0
                        if mode==0:
                            return absent if e==end else (e,9)
                        if x==4 and mode==1:
                            return absent if e==end else (e,5)
                        return e,x

                    for modes in product(range(3),repeat=n):
                        mode=modes[e]
                        expected=image(mode)
                        # z is made with the incoming mark hidden.
                        if mode and site:
                            z=absent if e==end else (e,7)
                        else:
                            z=expected
                        active=[z]
                        if mode and site:
                            # The new B or H for w, or a new side offer.
                            own=(e,x)
                            if x==4 and mode==1:
                                own=absent if e==end else (e,5)
                            active.append(own)
                            if own!=absent:
                                assert own<z
                                rescued+=1
                        winner=min(active)
                        assert winner==expected
                        checks+=1
                        for source,flag in enumerate(modes):
                            if not flag or (source==e and site):
                                continue
                            # An offer for v at source has its primary on
                            # another track. Source alone is shown here.
                            cost=image(2 if source==e else 0)
                            if cost!=absent:
                                assert winner<=cost and winner!=absent
                                extras+=1
                            else:
                                dropped+=1
    # Ordered left/right copies of a mark shared by several groups.
    splits=0
    for n in range(1,5):
        for size in range(1,5):
            for followed in product(range(size),repeat=n):
                for shown in product((False,True),repeat=n):
                    for i,chosen in enumerate(followed):
                        copies=[(int(j>chosen or (j==chosen and not shown[i])),j)
                                for j in range(size)]
                        assert copies==sorted(set(copies))
                        assert [j for d,j in copies if not d]==list(range(chosen+int(shown[i])))
                    splits+=1
    print(checks,'routes,',extras,'outside prefix checks,',dropped,'absent,',
          rescued,'new winners,',splits,'ordered splits')


def check():
    rng=Random(211221)
    assert order(Y)==order(Z)==4 and order(C)==3 and order(J.ty)==4
    terms=reads=rows=packed=disagree=0
    for n in range(1,6):
        for p in product([None],*(range(i) for i in range(1,n+1))):
            ids=list(range(1,n+1))
            choices=(permutations(ids) if n<=3 else
                     [ids,ids[::-1],rng.sample(ids,n)])
            for j,ext in enumerate(choices):
                x=term(p,ext)
                assert order(x.ty)==5
                want=expect(p,ext)
                for t,ans in want.items():
                    got=observe(3*n+2,lambda b,pin,z,*vs:run(x,t,b,z,vs))
                    assert got==ans,(p,ext,t,got,ans)
                    reads+=1
                for k in range(1,n+1):
                    i=p[k]
                    if i:
                        f=3*k-2
                        h=want['h'][0]
                        s=want['s'][0]
                        assert h.index(3*i-1)<h.index(f)<h.index(3*i)
                        assert s.index(3*i)<s.index(3*i-1)<s.index(f)
                        disagree+=1
                if n<=3 or (j==1 and p[-1] in (0,n-1)):
                    family=[]
                    for t in 'dthslr':
                        row=read(lambda b,g,pin:run(x,t,b,pin if t in 'slr' else b,
                                 [I]*(3*n+2),g,pin),t!='d')
                        check_row(row,True)
                        family.append(row)
                    assert normal(pack(family))==normal(J)
                    rows+=len(family)
                    packed+=1
                terms+=1
    print(terms,'typed terms,',reads,'open words,',disagree,
          'noninitial earlier references,',rows,'closed rows,',packed,
          'packed J equations')


if __name__=='__main__':
    check()
    route_tests()
