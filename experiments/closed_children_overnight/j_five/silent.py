"""A solved triple whose continuing sparse moves force L, R and miss."""
from itertools import product

from replay import I, J, K, ROW, lam, normal, o, order, pack
from rows import ALL, C, N, PAIRS, Y, at, callback, check_row, left, read, right, subset, tables


def supply(i,b,g):
    miss=K(K(b))
    if i==0:
        return lam([C],lambda c:c(left,K(b)))
    if i==1:
        return lam([C],lambda c:c(miss,K(c(right,I))))
    return lam([C],lambda c:c(miss,I))


def receiver(i,b,g,p,f,h):
    if i==0:
        return g(lam([o],lambda x:f(x,b)))
    if i==1:
        return h(g(lam([o],lambda x:f(b,x))))
    return g(I)


def entries(i):
    bits=0
    checks=0
    for level in range(2):
        for f,h in PAIRS:
            def row(b,g,p):
                hit=g(I) if level==0 else p
                return receiver(i,b,g,p,[K(K(b)),K(K(hit)),left,right][f],
                                [K(b),K(hit),I][h])
            r=read(row,level)
            accept=normal(r)==normal(ROW)
            check_row(r,accept)
            bits|=int(accept)*at(f,h,level)
            checks+=1
    return bits,checks


def sufficient(i,real,all_values):
    def succeeds(t):
        if i==0:
            return bool(t & at(2,0))
        if i==1:
            return bool(t & at(0,int(bool(t & at(3,2)))))
        return bool(t & at(0,2))
    for t,u in all_values.items():
        r=read(lambda b,g,p:supply(i,b,g)(callback(u,b,g,p)),False)
        check_row(r,succeeds(t))
    assert succeeds(real)
    # Retain all possible inside tests. If this fails then every subset fails too.
    tests=[None]+[(f,h) for f,h in PAIRS if 1 not in (f,h) and (real & at(f,h))]
    adequate=[]
    for t in tests:
        must=(real & ~ALL)|(at(*t) if t else 0)
        if all(succeeds(bit) for bit in all_values if subset(must,bit)):
            adequate.append(t)
    return adequate


def rows():
    x=lam([Y,C],lambda y,e:y(e))
    assert order(C)==3 and order(Y)==4 and order(x.ty)==5 and order(J.ty)==4
    _,all_values=tables()
    assert len(all_values)==45
    total=0
    closed=[]
    for i in range(3):
        real,n=entries(i)
        assert real in all_values
        total+=n+len(all_values)
        def trial(b,g,p):
            return x(supply(i,b,g),callback(lambda *args:receiver(i,*args),b,g,p))
        q=read(trial,False)
        check_row(q,True)
        closed.append(q)
        good=sufficient(i,real,all_values)
        assert good==[[(2,0)],[(3,2)],[(0,0),(0,2)]][i],good
        print('row',i+1,'sufficient continuing tests',good,'positive shifted tests',
              bin(real>>N).count('1'))
    assert normal(pack(closed))==normal(J)
    print(total,'table evaluations,',len(closed),'before rows and one packed equation')


def compatible():
    # At ground, bottom 0 and two different named holes 1 and 2.
    rel=lambda x,y:x==0 or y==0 or x==y
    data=range(3)
    inputs=[(x,y) for x,y in product(data,repeat=2) if rel(x,y)]
    def table(arity):
        # 0,1,2 denote constants, 3+i selects argument i.
        def act(i,vs):
            return i if i<3 else vs[i-3]
        related=[]
        for a,b in product(range(3+arity),repeat=2):
            if all(rel(act(a,x),act(b,y)) for x,y in
                   (zip(*pairs) for pairs in product(inputs,repeat=arity))):
                related.append((a,b))
        return related
    unary=table(1)
    binary=table(2)
    assert (3,0) in binary and (3,4) not in binary
    # y always gives the related callbacks one of these three related pairs.
    for second_call in data:
        assert (0,second_call) in unary
    for a,b in unary:
        for f,g in binary:
            # d1(e) always returns bottom, d2(e) returns h b.
            assert rel(0,b if b<3 else 0)
    assert (3,3) in unary and not rel(1,2)
    print(len(inputs),'ground,',len(unary),'unary,',len(binary),'binary related pairs')


if __name__=='__main__':
    rows()
    compatible()
