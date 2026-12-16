"""Reuse a branching slot across further calls. Local tests for cache.md."""
from collections import Counter
from itertools import product

from colours import guarded
from replay import I, J, S, lam, normal, o, order, pack
from rows import C, P, Y, at, callback, check_row, left, read, subset, tables
from silent import receiver, supply


def menus():
    inside,before=tables()
    counts=Counter()
    for level,values in enumerate((before,inside)):
        for i in range(3):
            def accepts(t):
                if i==0:
                    return bool(t&at(2,0))
                if i==2:
                    return bool(t&at(0,2))
                return bool(t&at(0,int(bool(t&at(3,2)))))
            for t,u in values.items():
                row=read(lambda b,g,p:supply(i,b,g)(callback(u,b,g,p)),level)
                check_row(row,accepts(t))
                counts['evaluated']+=1
                if not accepts(t):
                    continue
                if i!=1:
                    pos=at(2,0) if i==0 else at(0,2)
                elif not level and t&at(0,0):
                    pos=at(0,0)
                    counts['weak']+=1
                else:
                    pos=at(3,2)|at(0,1,1-level)
                    counts['pair']+=1
                assert subset(pos,t)
                assert all(accepts(v) for v in values if subset(pos,v))
                counts['inside' if level else 'before']+=1
    print('menus',dict(counts))


def family():
    # A supply is either a direct j with all controls missing,
    # or a restart at j with one control. A mask records active j.
    totals=Counter()
    for m in range(2,6):
        for restart in product((False,True),repeat=m):
            for active in product((False,True),repeat=m):
                if sum(active)<2:
                    continue
                totals['frames']+=1
                for j in range(m):
                    selected=2+j
                    if active[j]:
                        # Before, the old selector chooses j. At a restart
                        # the old control j is identity. Test distinct holes.
                        xs=list(range(5,5+m))
                        assert guarded(selected,selected,2,xs,0)==xs[j]
                        totals['before']+=1
                    # Only rows where the fresh F projects need a comparison.
                    # Old selector and old control j at this input.
                    older=[(selected,2 if restart[j] else 0)]
                    if restart[j]:
                        older.append((0,1))
                        if not active[j]:
                            older.append((0,0))
                    for b,h in older:
                        gate=1 if not active[j] else h if restart[j] else 2
                        for xs in product((0,1),repeat=m):
                            out=guarded(selected,b,gate,xs,1)
                            assert out>=xs[j]
                            totals['inside']+=1
                            if b==0 and xs[j]:
                                assert not guarded(selected,b,2,xs,1)
                                totals['unguarded']+=1
    assert totals['unguarded']
    # A missed older control can matter. A second before request of the
    # same restart kind could have used the weak move at the stored call.
    assert guarded(3,0,0,[0,1],1)==0
    print('family',dict(totals))


def term(n,mode):
    def build(y,e):
        def layer(st):
            if len(st)<n:
                return y(lam([P,S],lambda f,h:layer(st+[(f,h)])))
            def result(z):
                a=st[0][1](z)
                for f,h in st[1:]:
                    a=h(f(z,a))
                return a
            return e(st[0][0],lam([o],result))
        def changed(st):
            if len(st)<n:
                return y(lam([P,S],lambda f,h:changed(st+[(f,h)])))
            first,control=st[0]
            def result(z):
                a=control(z)
                # At every needed shifted test one of the controls hits
                # and all the others pass or hit. The filler is pure.
                aux=control(e(left,I))
                for f,h in st[1:]:
                    aux=h(aux)
                    q=first(f(z,aux),f(aux,a))
                    a=h(f(q,control(q)) if mode=='guarded' else q)
                return a
            return e(first,lam([o],result))
        return layer([]) if mode=='literal' else changed([])
    return lam([Y,C],build)


def repeated():
    totals=Counter()
    for n in range(1,6):
        for mode in ('literal','guarded','bare'):
            t=term(n,mode)
            assert order(t.ty)==5 and order(J.ty)==4
            rs=[]
            for i in range(3):
                row=read(lambda b,g,p:t(supply(i,b,g),
                     callback(lambda *args:receiver(i,*args),b,g,p)),False)
                ok=mode!='bare' or n==1 or i!=1
                check_row(row,ok)
                totals['rows']+=1
                totals['failed']+=not ok
                rs.append(row)
            assert (normal(pack(rs))==normal(J))==(mode!='bare' or n==1)
            totals['packed']+=1
    print('repeated',dict(totals))


if __name__=='__main__':
    menus()
    family()
    repeated()
