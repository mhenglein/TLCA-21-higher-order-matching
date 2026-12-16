"""Tests for the finite colour and slot constructions in colours.md."""
from collections import Counter
from itertools import product
from random import Random

from one import B, H, T
from paired import read_pair
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import P, check_row, left, read, right
from source import codes, reduced


def tree(words,ids,skip,stats):
    """Split distinct first letters by a binary mask, omitting empty tails."""
    prefix=[]
    while True:
        heads={i:next((x for x in words[i] if x not in skip),None) for i in ids}
        if len(set(heads.values()))>1:
            break
        x=next(iter(heads.values()))
        if x is None:
            return tuple(prefix),None
        prefix.append(x)
        skip=skip|{x}
    x=next(a for a in heads.values() if a is not None)
    mask={i:(-1 if a is None else int(a!=x)) for i,a in heads.items()}
    # Direct evaluation of the expression with earlier unaries I, the
    # chosen head mapped to K left, and every other head to K right.
    env={a:(T if a in skip else int(a!=x)) for i in ids for a in words[i]}
    for i in ids:
        out=-1
        for j in reversed(words[i]):
            if env[j]!=T:
                out=env[j]
        assert out==mask[i]
        stats['masks']+=1
        stats['misses']+=out<0
    kids=[]
    for b in (0,1):
        group=[i for i in ids if mask[i]==b]
        assert len(group)<len(ids)
        kids.append(tree(words,group,skip,stats) if group else ((),None))
    return tuple(prefix),(mask,kids)


def replay(t,i):
    word,branch=t
    if branch is None:
        return word,0
    mask,kids=branch
    tail,cost=((),0) if mask[i]<0 else replay(kids[mask[i]],i)
    return word+tail,1+cost


def groups():
    stats=Counter()
    def check(words):
        t=tree(words,range(len(words)),set(),stats)
        for i,w in enumerate(words):
            readback,depth=replay(t,i)
            assert readback==reduced(w) and depth<len(words)
            stats['words']+=1
            stats['maximum']=max(stats['maximum'],depth)
        stats['families']+=1
    for words in product(codes(3),repeat=3):
        check(words)
    rng=Random(211225)
    for n in range(1,9):
        for _ in range(80):
            check([tuple(rng.choices(range(12),k=rng.randrange(26))) for _ in range(n)])
    print(dict(sorted(stats.items())))


def apply(index,xs):
    return index if index<2 else xs[index-2]


def guarded(slot,query,guard,xs,aux):
    parts=[apply(slot,[x if i==j else aux for j in range(len(xs))])
           for i,x in enumerate(xs)]
    return apply(guard,[apply(query,parts)])


def guards():
    inside=before=needs=0
    for arity in range(1,6):
        choices=range(arity+2)
        for values in product((B,H),repeat=arity):
            for slot,gate,guard in product(choices,choices,range(3)):
                if slot!=B and not (guard==H or (gate!=B and guard==T)):
                    if apply(slot,values)==H and gate==B and guard==T:
                        assert guarded(slot,gate,guard,values,H)==B
                        needs+=1
                    continue
                assert guarded(slot,gate,guard,values,H)>=apply(slot,values)
                inside+=1
        # Use distinct ground holes to test actual projections.
        args=tuple(3+j for j in range(arity))
        for j in range(arity):
            assert guarded(j+2,j+2,T,args,B)==args[j]
            before+=1
    print(inside,'inside comparisons,',before,'before projections,',
          needs,'failures with a missing query and no guard')


def rows():
    # f is a binary selector, v is the extra guard and h the inside helper.
    C=arrow(P,S,o,o)
    Y=arrow(C,o)
    X=arrow(Y,P,P,o,o,o,o)
    def body(y,q,e,l,r,z):
        def call(f,v,h):
            return e(v(q(f(l,h),f(h,r))),z)
        return y(lam([P,S,o],call))
    term=lam([Y,P,P,o,o,o],body)
    assert term.ty==X and order(X)==5 and order(J.ty)==4
    selected=('left','right','missing','guard','other')
    def run(b,g,p,label,edit=False):
        miss=lam([o,o],lambda x,y:b)
        if label=='missing':
            # The same callback continues even on a miss at f.
            y=lam([C],lambda c:c(miss,I,b))
            return term(y,miss,right,b,b,g(I))
        if label in ('left','right'):
            first=label=='left'
            f=left if first else right
            y=lam([C],lambda c:c(f,I,b))
            return term(y,f,left,g(I) if first else b,b if first else g(I),b)
        if label=='guard':
            y=lam([C],lambda c:c(left,I if edit else K(p),p))
            return term(y,miss,left,p,b,b)
        y=lam([C],lambda c:c(right,I,p))
        return term(y,left,left,b,p,b)
    for edited in [False,True]:
        rows=[]
        for j,label in enumerate(selected):
            a=read(lambda b,g,p:run(b,g,p,label,edited),j>=3)
            check_row(a,not (label=='guard' and edited))
            rows.append(a)
        assert (normal(pack(rows))==normal(J))!=edited

    # Expose the two selected source positions using fresh wrappers.
    for first in [True,False]:
        def tagged(b,g,a,d):
            f=left if first else right
            return term(lam([C],lambda c:c(f,I,b)),f,left,a(g(I)),d(g(I)),b)
        assert read_pair(2,tagged)==((int(not first),),())
    print('two marked sources, ten closed rows, two packed J equations')


if __name__=='__main__':
    groups()
    guards()
    rows()
