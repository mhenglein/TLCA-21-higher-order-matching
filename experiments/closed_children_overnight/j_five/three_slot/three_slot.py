"""Three slots, six names, minimum 15559.  Frozen input 58bf79398b447577e57af09604aa008056090e64.
Run with Python 3.12 without -O. By default use the scripts in this checkout.
Set TLCA_DRAFT to test against another checkout of the pinned dependencies. No repository writes. No search needed for the word.
--all reads each distinct decoded demand, checking hit source and all listed reversed comparisons.
--typed also checks closed terms for s=1,2,3. Default only constructs and audits the data.
X_a=2a and Y_a=2a+1. Tests are in physical X,Y order within each row.
"""
from collections import Counter,defaultdict
from dataclasses import dataclass
from itertools import product,count
from types import FunctionType
import os,sys
from pathlib import Path
root=Path(os.environ.get("TLCA_DRAFT",Path(__file__).resolve().parents[4]))
sys.path.insert(0,str(root/"experiments/closed_children_overnight/j_five"))
from both_orders import (P,b,book,cost,encoder,g,iterative,lam,node,o,order,recover,row,
                         ty,validate,source_at,supply,embedding)
from bounded_returns import normal,I
from both_codes import Term,U
from both_series import close
from both_cut_orders import verify

# A physical position can be used on both sides of a selector.
@dataclass(eq=False)
class Place:
    label:int
    idx:int=-1

def bits(h):
    j=h.rfind('l')
    return None if j<0 else j-int(0<=h.rfind('r')<j)

def groups(seq):
    labels=sorted(set(x//2 for x in seq))
    return {i:tuple(x for x in seq if x//2==i) for i in labels}

def sig(seq):
    q=sum(len(g)==2 for g in groups(seq).values())
    return q,len(seq)-2*q

def number(t):
    return sum(int(x=='r')<<i for i,x in enumerate(reversed(t)))

def inorder(v,m):
    return (2*number(v)+1)*2**(m-1-len(v))-1

def available(h):
    j=h.rfind('l')
    last=h.rfind('r')
    return tuple(i for i in range(j) if i!=last) if j>=0 else ()

def alph(s):
    return tuple(range(1,2*s,2))+tuple(range(0,2*s,2))

def whole(seq):
    w=()
    for x in reversed(seq):
        w=w+(x//2,)+w
    return w

def all_last(tail):
    labels=sorted(set(x//2 for x in tail))
    groups={a:[x for x in tail if x//2==a] for a in labels}
    ps=tuple(a for a in labels if len(groups[a])==2)
    ss=tuple(a for a in labels if len(groups[a])==1)
    n=len(tail)
    if ps:
        schedule=(ss+ps+ss+ps+ps)*(2**(n-2))
    else:
        schedule=ss*2**max(n-1,0)
    perms=[tuple(x for a in [b for b in labels if b!=z]+[z] for x in groups[a]) for z in labels] or [()]
    assert len(schedule)==sum((2**len(groups[a])-1)*2**(n-len(groups[a])) for a in labels)
    return perms,schedule

def all_labels(p,z):
    n=2*p+z
    return (3*p*(2**(n-2)) if p else 0)+(z*(2**(n-1)) if z else 0)

def dirs(n):
    return map(''.join,product('lr',repeat=n))

def unused(h,taken):
    eligible=available(h)
    assert 'l' in h and len(eligible)==bits(h) and set(taken)<=set(eligible)
    return tuple(i for i in eligible if i not in taken)

def fixed(seq,positions,terminals=None):
    """A fixed-order tree, whose fresh tests have the listed inorder positions."""
    if terminals is None:
        terminals={}
    def rec(path):
        j=len(path)
        if j==len(seq):
            return terminals.get(path)
        t=positions[inorder(path,len(seq))]
        assert t.label==seq[j]//2
        return ('first',seq[j],t),rec(path+'l'),rec(path+'r')
    return rec('')

def partition(seq,how):
    d=groups(seq)
    p,z=how
    ps=[l for l in d if len(d[l])==2]
    ss=[l for l in d if len(d[l])==1]
    aset=set(ps[:p]+ss[:z])
    A=tuple(x for x in seq if x//2 in aset)
    B=tuple(x for x in seq if x//2 not in aset)
    assert sig(A)==how and len(A)>=len(B)>0
    return A,B

checks=defaultdict(Counter)
def weave(A,B,aa,bb):
    m=len(aa)
    assert m==2**len(B) and len(bb)==2**len(A)
    out=[]
    afirst=[]
    bfirst=[]
    wA=whole(A)
    wB=whole(B)
    r=len(bb)//m
    for i,block in enumerate(aa):
        labels=tuple(x.label for x in block)
        word=wA[r*i:r*(i+1)]
        goals=set(labels)
        seen=set()
        c=0
        for x in labels:
            seen.add(x)
            if seen==goals:
                c+=1
                seen.clear()
        checks[sig(A),sig(B),r][c]+=1
        try:
            picks=list(embedding(word,labels))
        except Exception as e:
            print("failed",sig(A),sig(B),r,i,word,labels,flush=True)
            raise e
        assert [labels[j] for j in picks]==list(word)
        start=0
        for t in range(r):
            small=bb[r*i+t]
            out.extend(small)
            if i and t==0:
                bfirst.append(next(x for x in small if x.label==wB[i-1]))
            if t<len(picks):
                afirst.append(block[picks[t]])
                out.extend(block[start:picks[t]+1])
                start=picks[t]+1
        out.extend(block[start:])
    assert [t.label for t in afirst]==list(wA)
    assert [t.label for t in bfirst]==list(wB)
    return out,afirst,bfirst

def plan(p,z,h,spent):
    if p+z==0:
        return 'done'
    if 'l' not in h or bits(h)==spent:
        return 'fresh'
    e=bits(h)-spent
    assert e>=1
    mix={(4,2):(3,0),(3,3):(3,0),(2,4):(2,0),(1,5):(0,4),(0,6):(0,3),(0,5):(0,4)}
    if (p,z) in mix:
        return mix[p,z]
    if e==1 and p+z==3:
        return ((0,2),(1,0),None,(2,0))[p]
    if p==0 and z==4:
        if e==3:return (0,3)
        if e>=4:return 'quad'
    assert 2**e>=p+z and p+z<=4,(p,z,h,spent,e)
    return 'all'

def power(n):
    return (n-1).bit_length()

def pivot_order(seq,q):
    labels=all_last(seq)[1]
    m=len(labels)//2
    assert len(labels)==2*m and labels[:m]==labels[m:]
    before,after=labels[m-1],labels[m]
    assert before!=after
    other=[a for a in sorted(set(labels)) if a not in (before,after)]
    pivots=[before]+other[:q-2]+[after]
    seats=tuple(Place(v) for v in labels[:m]+tuple(pivots[1:-1])+labels[m:])
    pivotpos={a:m+i-1 for i,a in enumerate(pivots)}
    return seats,pivots,pivotpos

def choices(h,taken,ids,finish):
    assert set(ids)<=set(unused(h,taken))
    def select(prefix):
        if len(prefix)==len(ids):
            return finish(number(prefix))
        return ('bit',ids[len(prefix)]),select(prefix+'l'),select(prefix+'r')
    return select('')

def endings(h,taken,seq,seats,omit=None):
    labels=tuple(pos.label for pos in seats)
    g=groups(seq)
    targets=[a for a in g if a!=omit]
    newbits=unused(h,taken)[:power(len(targets))]
    assert len(newbits)==power(len(targets))
    def make(n):
        goal=targets[n%len(targets)]
        order=tuple(x for a in list(k for k in g if k!=goal)+[goal] for x in g[a])
        return fixed(order,[seats[j] for j in embedding(whole(order),labels)])
    return choices(h,taken,newbits,make)

def triple(seq,h,taken):
    q=3
    seats,pivots,pivotpos=pivot_order(seq,q)
    vars_=unused(h,taken)[:power(q)]
    assert len(vars_)==power(q)
    taken2=taken+vars_
    def make(j):
        a=pivots[j%q]
        v=groups(seq)[a][0]
        s=tuple(x for x in seq if x!=v)
        k=pivotpos[a]
        return (('first',v,seats[k]),
                endings(h+'l',taken2,s,seats[:k],a),
                endings(h+'r',taken2,s,seats[k+1:],a))
    return list(seats),choices(h,taken,vars_,make)

def tri(seq,h,taken,seats,full):
    g=groups(seq)
    if not full:return endings(h,taken,seq,seats)
    assert sig(seq)==(0,3) and len(unused(h,taken))>=3
    ids=unused(h,taken)[:2]
    def make(j):
        a=list(g)[j%3]
        x,=g[a]

        other=[b for b in g if b!=a]
        def alternating(side):
            vals=[t.label for t in side if t.label in other]
            return len([b for i,b in enumerate(vals) if i==0 or b!=vals[i-1]])>=4
        k=next(k for k,u in enumerate(seats) if u.label==a and
               alternating(seats[:k]) and alternating(seats[k+1:]))
        rest=tuple(y for y in seq if y!=x)
        return (('first',x,seats[k]),
            endings(h+'l',taken+ids,rest,seats[:k]),
            endings(h+'r',taken+ids,rest,seats[k+1:]))
    return choices(h,taken,ids,make)

def quartet(seq,h,taken):
    assert sig(seq)==(0,4)
    names=list(groups(seq))
    def half(d):
        return "1230123021320132" if d else "123012301230123"
    left=True
    right=len(unused(h,taken))>=5
    L=list(map(int,half(left)))
    R=[3-int(x) for x in half(right)[::-1]]
    seats=[Place(names[i]) for i in L+list(range(4))+R]
    ids=unused(h,taken)[:2]
    def make(j):
        x,=groups(seq)[names[j]]
        v=tuple(y for y in seq if y!=x)
        p=len(L)+j
        return (('first',x,seats[p]),
                tri(v,h+'l',taken+ids,seats[:p],left),
                tri(v,h+'r',taken+ids,seats[p+1:],right))
    return seats,choices(h,taken,ids,make)

class Program:
    def __init__(self,s):
        self.s=s
        self.seq=alph(s)
        self.designs=Counter()
        self.blocks=[]
        places,self.actions=self.build(self.seq,'',())
        assert len(set(places))==len(places)
        self.names=[]
        for i,t in enumerate(places):
            t.idx=i
            self.names.append(t.label)
        self.history=Counter()
        self.tree=self.realize(self.actions,(),'',(),{},-1,len(places))
        verify(self.names,self.tree)

    def pair(self,a,h,op,tag,selectors):
        slots=[]
        for i in range(self.s):
            x,y=2*i,2*i+1
            d,e=h[a.index(x)],h[a.index(y)]
            if x not in op and y not in op:
                slots.append((d+e).upper())
                continue
            def entry(z,d,e):
                if z in op:
                    return op[z]
                assert (z^1) in selectors and (z^1) in op
                return '*'+d+'-' if tag=='self' else '+'+d+e
            slots.append((entry(x,d,e),entry(y,e,d)))
        return tuple(slots)

    def build(self,seq,h,taken):
        p,z=sig(seq)
        act=plan(p,z,h,len(taken))
        self.designs[act,p,z]+=1
        if act=='done':
            return [],None
        if act=='fresh':
            j=next((x for x in seq if x^1 in seq),seq[0])
            rest=tuple(y for y in seq if y!=j)
            before,left=self.build(rest,h+'l',taken)
            after,right=self.build(rest,h+'r',taken)
            pos=Place(j//2)
            return before+[pos]+after,(('first',j,pos),left,right)

        if act=='quad':
            seats,t=quartet(seq,h,taken)
            assert len(seats)==35+int(len(unused(h,taken))>=5)
            self.designs['quad',len(seats)]+=1
            return seats,t
        if act=='all':
            if p+z==3 and len(unused(h,taken))>=3:
                seats,t=triple(seq,h,taken)
                assert len(seats)==all_labels(p,z)+1
                self.designs['triple',p,z]+=1
                return seats,t
            seats=[Place(i) for i in all_last(seq)[1]]
            assert len(seats)==all_labels(p,z)
            return seats,endings(h,taken,seq,seats)
        i=unused(h,taken)[0]
        A,B=partition(seq,act)
        aparts,ta=[],{}
        bparts,tb=[],{}
        for v in dirs(len(A)):
            child,ta[v]=self.build(B,h+v,taken+(i,))
            bparts.append(child)
        for v in dirs(len(B)):
            child,tb[v]=self.build(A,h+v,taken+(i,))
            aparts.append(child)
        positions,firstA,firstB=weave(A,B,aparts,bparts)
        self.blocks.append((h,A,B,i,tuple(map(len,aparts)),tuple(map(len,bparts))))
        return positions,(('bit',i),fixed(A,firstA,ta),fixed(B,firstB,tb))

    def realize(self,action,a,h,loc,taken,lo,hi):
        assert len(loc)==len(a)==len(h)
        if action is None:
            assert sorted(a)==sorted(self.seq)
            self.history['leaves']+=1
            z=h.rfind('l')
            if z<0:
                return None
            W=T=None
            for j,x in enumerate(a):
                if h[j]=='l' or j in taken:
                    continue
                route=W if j<z else T
                sides=(route,None) if h[a.index(x^1)]=='l' else (None,route)
                t=node(loc[j],1-x%2,*sides)
                if j<z:
                    W=t
                else:
                    T=t
            w=a[z]
            sides=(W,T) if h[a.index(w^1)]=='l' else (T,W)
            return node(loc[z],1-w%2,*sides)
        event,left,right=action
        if event[0]=='bit':
            _,j=event
            assert j in unused(h,taken) and hi<len(self.names)
            self.history['bits']+=1
            return node(loc[j],1-a[j]%2,
                        self.realize(left,a,h,loc,{**taken,j:'l'},lo,hi),
                        self.realize(right,a,h,loc,{**taken,j:'r'},lo,hi))
        _,x,t=event
        assert x not in a and lo<t.idx<hi and self.names[t.idx]==x//2
        self.history['fresh']+=1
        return node(t.idx,x%2,
                    self.realize(left,a+(x,),h+'l',loc+(t.idx,),taken,lo,t.idx),
                    self.realize(right,a+(x,),h+'r',loc+(t.idx,),taken,t.idx,hi))

    def rows(self):
        def walk(v,a,h,loc,reads):
            opbits={a[j]:'+'+h[j]+d for j,(d,k) in reads.items()}
            if v is not None:
                event,left,right=v
                if event[0]=='bit':
                    _,j=event
                    assert j in unused(h,reads)
                    for d,e in zip('lr',(left,right)):
                        yield from walk(e,a,h,loc,{**reads,j:(d,len(h))})
                    return
                _,x,t=event
                trial={y:'-' for y in self.seq}
                trial.update({y:h[j]+'-' for j,y in enumerate(a)})
                trial.update(opbits)
                trial[x]='!'
                row=tuple((trial[2*j],trial[2*j+1]) for j in range(self.s))
                yield ('witness',a,h,reads,x),row,t.idx,()
                for d,e in zip('lr',(left,right)):
                    yield from walk(e,a+(x,),h+d,loc+(t.idx,),reads)
                return
            z=h.rfind('l')
            if z==-1:
                return
            ids={v:j for j,v in enumerate(a)}
            def d(x):
                return h[ids[x]]
            def plus(x):
                return '+'+d(x)+d(x^1)
            def make(tag,op,extra=None):
                op=dict(op)
                for x,value in opbits.items():
                    if op.get(x)=='!r':
                        assert tag=='order' and reads[ids[x]][1]>z
                        continue
                    assert ids[x]<z and op.get(x) not in ('!l','!','l!','l+ll','l+lr')
                    op[x]=value
                return (tag,a,h,reads,extra),self.pair(a,h,op,tag,opbits)
            w=a[z]
            late={v:h[k]+'-' if k!=z else 'l!' for k,v in enumerate(a)}
            yield *make('late',late),loc[z],()
            yield *make('self',{w:'!l',w^1:'*'+d(w^1)+'-'}),loc[z],()
            p=h.rfind('r',0,z)
            if p>=0:
                v=a[p]
                op={v:'!r',w:plus(w)}
                for x in (v^1,w^1):
                    op.setdefault(x,plus(x))
                yield *make('order',op,p),loc[p],(loc[z],)
            for j in range(z+1,len(a)):
                v=a[j]
                op={v:'!r',w:'l+l'+('l' if d(w^1)=='r' else 'r')}
                if w^1!=v:
                    op[w^1]=plus(w^1)
                    op[v^1]=plus(v^1)
                yield *make('parent',op,j),loc[j],(loc[z],)
        yield from walk(self.actions,(),'',(),{})

class Tail(Program):
    def __init__(self,s):
        super().__init__(s)
        self.oldsize=N=len(self.names)
        t=self.actions
        right=[]
        while t is not None:
            e,l,t=t
            assert e[0]=='first'
            right.append((e[1],e[2].idx))
        assert tuple(x for x,j in right)==self.seq
        assert right[-1][1]==N-1
        self.last=right[-1][0]
        self.keys=tuple(x for x,_ in right[:-1])
        self.names+=[x//2 for x in self.keys]
        reply=None
        for k,w in reversed(list(enumerate(self.keys))):
            reply=node(N+k,1-w%2,None,reply)
        reply=node(N-1,1-self.last%2,None,reply)
        for k,w in reversed(list(enumerate(self.keys))):
            reply=node(N+k,w%2,reply,node(N+k,1-w%2))
        def put(v):
            if v is None:
                return reply
            a,left,right=v
            return a,left,put(right)
        self.tree=put(self.tree)
        verify(self.names,self.tree)
    def extra(self):
        N=self.oldsize
        n=len(self.keys)
        def pair(x,fields):
            values=dict(zip(self.keys,fields))
            values[self.last]=x
            return tuple((values[2*i],values[2*i+1]) for i in range(self.s))
        yield ('main',),pair('!r',['rl-']*n),N-1,tuple(range(N,N+n))
        for j in range(n):
            yield ('mark',j),pair('r-',['rl-']*j+['r!']+['r-']*(n-1-j)),N+j,()
            args=['r+lr']*n
            args[-1]='rl-'
            args[j]='r!l'
            yield ('protect',j),pair('+rr',args),N+j,tuple(range(N+j+1,N+n))
    def rows(self):
        yield from super().rows()
        yield from self.extra()

def encode(s,names,tr):
    def term(y, spare):
        def write(fs,v):
            if v is None:
                return spare
            (idx,j),left,right=v
            return fs[idx][j](write(fs,left),write(fs,right))
        def alloc(fs):
            if len(fs)==len(names):
                return write(fs,tr)
            code=book(3)[names[len(fs)]]
            return y(lam([P]*3,lambda *vs:recover(3,vs,code,lambda ab:alloc(fs+(ab,)),spare)))
        return alloc(())
    ans=lam([ty(3),o],term)
    validate(ans,set())
    assert order(ans.ty)==5 and cost(ans)==len(names)
    return ans

def open_codes(s):
    ops=[Term(U,'var') for _ in range(s)]
    z=Term(U[0],'var')
    enc=encoder(3,ops)
    for i in range(s):
        cb=lam([P]*3,lambda *vs:recover(3,vs,book(3)[i],lambda pair:z(*pair),b))
        lhs=close([*ops,z,b],enc(cb))
        rhs=close([*ops,z,b],ops[i](z))
        validate(lhs,set())
        assert normal(lhs)==normal(rhs)
    print(s,'open conversions for short encoder',flush=True)

def extended_normal():
    return FunctionType(normal.__code__,dict(normal.__globals__,count=lambda n,d:count(n*20,d)))

def run(model,decoded=False,typed=False):
    s=model.s
    print(s,model.oldsize,len(model.keys),len(model.names),dict(model.history),flush=True)
    stats=Counter()
    seen={}
    if typed:
        norm=extended_normal()
        want=normal(row(g(I),0))
        ans=encode(s,model.names,model.tree)
    for key,spec,i,pairs in model.rows():
        stats['raw']+=1
        if spec in seen:
            assert seen[spec]==(i,pairs),(key,spec,(i,pairs),seen[spec])
            continue
        seen[spec]=(i,pairs)
        stats['distinct']+=1
        stats[key[0]]+=1
        if typed:
            u=encoder(3,[supply(t) for t in spec])
            validate(u,{b,g})
            assert order(u.ty)==4
            closed=row(ans(u,b),0)
            assert iterative(closed,10_000_000) and norm(closed)==want,(key,spec)
            stats['typed']+=1
        if decoded:
            src,steps=source_at(model.tree,model.names,spec)
            assert src==i,(key,spec,i,src)
            stats['checked']+=1
            stats['longest']=max(stats['longest'],steps)
            for j in pairs:
                assert i<j and source_at(model.tree,model.names,spec,(i,j))[0] is None,(key,spec,i,j)
                stats['flips']+=1
    print(s,dict(stats),flush=True)

if __name__=='__main__':
    assert __debug__
    sys.setrecursionlimit(5000)
    if '--typed' in sys.argv:
        for i in range(1,7):
            open_codes(i)
    for s,target in [(1,4),(2,19),(3,101),(6,15559)]:
        checks.clear()
        model=Tail(s)
        assert len(model.names)==target
        if s==6:
            for k,v in sorted(checks.items()):
                print('part sizes, ratio, blocks, min rounds',*k,sum(v.values()),min(v))
            for word in ('ll','lr','rl','rr'):
                root=model.actions
                for c in word:
                    root=root[1+(c=='r')]
                def all_ids(t):
                    if t is not None:
                        if t[0][0]=='first': yield t[0][2].idx
                        yield from all_ids(t[1])
                        yield from all_ids(t[2])
                pos=set(all_ids(root))
                assert max(pos)-min(pos)+1==len(pos)
                print(word,len(pos))
        run(model,'--all' in sys.argv,'--typed' in sys.argv and s<=3)
