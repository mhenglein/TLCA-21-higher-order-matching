"""Two current bits after a nonempty prefix. Run with python3 -B groupzero.py.
Uses pinned code for the unmodified rows, suffix embeddings, switches and evaluator.
All common names and positions use list indices from zero. The order of current
bits is x_i then y_(q or k). On 1 and 2, if the lower endpoint is still needed,
read the upper mate and then the first selected prefix mate.
"""
from typed import *
from both_orders import worst,word,embedding,words
from itertools import product
from collections import Counter
import both_three_codes as tc

def J(t,d):
    return 1+sum(3*4**(t-1-j//2**d) for j in range(t))

def price(s):
    def group0(t,r):
        b=1 if r==0 else 0
        if t<=2+b:
            return J(t,b)
        return 3*J(t-1,2)+group0(t-1,r)
    left=[group0(s-1,r) for r in range(3)]
    rest=sum(3*J(t,2) for t in range(s-1))
    return left,rest,depth(3,2*s-1)

class Interval:
    def __init__(self,names,s,a,r,start,w):
        t=s-start//2
        self.prefix=w
        self.start=start
        self.r=r
        self.has_skip=len(w)<start-2*a-2
        self.new=(a==0 and bool(w))
        if self.new:
            self.move_lower=not r or self.has_skip
            if self.move_lower:
                bits=['X','Y']
            else:
                assert w==(2,3) and r in (1,2)
                bits=['X' if r==1 else 'Y',2]
            self.used=bits
        else:
            assert not w
            bits=ic.groups(a,r)
            self.move_lower=False
            n=min(max(1,t),2**len(bits))
            self.used=bits[:(n-1).bit_length()]
            if not r and (a,0) not in self.used:
                self.used.append((a,0))
        n=min(max(1,t),2**len(bits))
        perms,schedule=worst(tuple(range(start//2,s)),n)
        assert len(schedule)+1==J(t,len(bits))
        vs=[w+tuple(start+j-2 for j in v) for v in words(t+1)[:-1]]
        self.variants=[]
        nselect=len(bits) if self.new else (n-1).bit_length()
        for k,string in enumerate(product('lr',repeat=nselect)):
            val=dict.fromkeys(bits,'r')
            val.update(zip(bits,string))
            perm=perms[k % n]
            positions=tuple(embedding(word(perm),schedule))
            shift={v:len(names)+j for v,j in zip(vs,positions)}
            assert len(shift)==4**t-1
            assert all(schedule[idx-len(names)]==perm[v[-1]//2-start//2] for v,idx in shift.items())
            self.variants.append((val,perm,shift))
        names.extend(schedule)
        self.anchor=len(names)
        names.append(w[-1]//2 if w else a)

def allocate(s,force=False):
    names,roots,cuts=[],{},{}
    def alloc(a,r,start,w):
        t=s-start//2
        if a==0 and not w and (t>2+(r==0) or (force and t)):
            for u in [(start,start+1),(start,),(start+1,),()]:
                alloc(a,r,start+2,u)
        else:
            interval=Interval(names,s,a,r,start,w)
            cuts[a,r,start,w]=interval
            assert (a,r,w) not in roots
            roots[a,r,w]=interval.anchor
    for a,r in product(range(s),range(3)):
        alloc(a,r,2*a+2,())
    return names,roots,cuts

def make(s,roots,cuts):
    def exit_tree(a,r):
        q,i,k=[roots[a,c,()] for c in range(3)]
        def prefix(d,w):
            leaf=cuts.get((a,r,d,w))
            if leaf is not None:
                return choose(leaf,leaf.variants,0)
            left=w+(d,)
            return node(roots[a,r,left],1-d%2,prefix(d+1,left),prefix(d+1,w))
        def choose(leaf,branches,j):
            if j==len(leaf.used):
                (_,_,shift),=branches
                return scan(leaf,leaf.start,leaf.prefix,shift)
            var=leaf.used[j]
            if var=='X':
                pos=(i,1)
            elif var=='Y':
                pos=(q if r!=2 else k,0)
            elif isinstance(var,int):
                pos=(roots[a,r,tc.seen(leaf.prefix,var)],var%2)
            else:
                c,slot=var
                pos=(roots[c,slot+1,()],1-slot)
            def arm(d):
                active=[v for v in branches if v[0][var]==d]
                return choose(leaf,active,j+1) if active else None
            return node(*pos,arm('l'),arm('r'))
        def scan(leaf,d,w,shift):
            if d<2*s:
                left=w+(d,)
                return node(shift[left],1-d%2,scan(leaf,d+1,left,shift),scan(leaf,d+1,w,shift))
            z=w[-1] if w else 2*a
            W=node(roots[a-1,2,()],0) if a and not r else None
            T=None
            for u in range(2*a+2,2*s):
                if u in w:
                    continue
                route=W if u<z else T
                sides=(route,None) if u^1 in w else (None,route)
                history=tc.seen(w,u)
                idx=shift[history] if history in shift else roots[a,r,history]
                mate=node(idx,u%2,*sides)
                if u<z:
                    W=mate
                else:
                    T=mate
            if leaf.new:
                if leaf.move_lower:
                    main=W
                elif r==1:
                    main=node(q,0,W,None)
                else:
                    assert r==2
                    main=node(i,1,None,W)
            elif r==2:
                main=node(i,1,None,node(k,0,W if w else T))
            elif r==1:
                main=node(i,1,node(q,0),W if w else T)
            else:
                main=node(q,0,W,None if w else T)
            if not w:
                return main
            arms=(main,T) if z^1 in w else (T,main)
            return node(shift[w] if w in shift else roots[a,r,w],z%2,*arms)
        return prefix(2*a+2,())
    stem=None
    for a in reversed(range(s)):
        q,i,k=(roots[a,r,()] for r in range(3))
        stem=node(i,0,node(q,1,exit_tree(a,0),exit_tree(a,1)),node(k,1,exit_tree(a,2),stem))
    return stem

def cases(s,roots,cuts):
    _,_,old=tc.plan(s)
    lookup={i:tag for tag,i in old.items()}
    for key,spec,hit,compare in tc.cases(s,old):
        tag,a=key[:2]
        p=key[2] if len(key)>2 else None
        if tag=='control' and p in (1,3,7):
            yield key,spec,roots[lookup[hit]],()
            continue
        if tag in ('root','second'):
            continue
        r=(1 if p in (2,4) else 2) if tag=='control' else (0 if tag=='boundary' else p)
        w=key[3] if len(key)>3 else ()
        chosen=w[:-1] if tag=='parent' else w
        for start in range(2*a+2,2*s+1,2):
            leaf=cuts.get((a,r,start,ic.selected(a,chosen,start)))
            if leaf is not None:
                break
        assert leaf is not None
        if tag=='witness' and w[-1]<start:
            yield ('prefix',a,r,w),spec,roots[lookup[hit]],()
            continue
        # The old lower endpoint now follows from the skipped prefix test.
        if tag=='start' and leaf.new and leaf.move_lower and w[-1]>=start:
            assert r in (1,2) and leaf.has_skip
            continue
        for num,(val,perm,shift) in enumerate(leaf.variants):
            if tag=='boundary' and 'l' in val.values():
                continue
            out=list(spec)
            if leaf.new:
                assert tag in ('self','late','parent','order','start','witness')
                if leaf.move_lower:
                    x=('+r' if r==2 else '+l')+val['X']
                    y=('+r' if r==1 else '+l')+val['Y']
                    if tag=='start':
                        assert r and w[-1]<start
                        if r==1: y='!r'
                        else: x='!r'
                elif r==1:
                    x='+l'+val['X']
                    y={'start':'!r','order':'+rl'}.get(tag,'r-')
                else:
                    assert r==2
                    y='+l'+val['Y']
                    x={'start':'!r','order':'+rr'}.get(tag,'r-')
                out[0]=(x,y)
                if not leaf.move_lower:
                    assert leaf.prefix==(2,3)
                    oldpair=out[1]
                    if isinstance(oldpair,str):
                        assert oldpair=='LL'
                        oldpair=('+ll','+ll')
                    out[1]=oldpair[0],'+l'+val[2]
            else:
                for c in range(a):
                    out[c]=tuple('+r'+val[c,j] for j in range(2) if (c,j) in val)
                if r==0:
                    if a:
                        out[a-1]=out[a-1][0],'!r' if tag in ('start','boundary') else 'r-'
                    y='+ll' if tag in ('start','boundary','order') else spec[a][1]
                    out[a]='+l'+val[a,0],y
            for x,y in enumerate(perm,start//2):
                out[y]=spec[x]
            def lift(j):
                c,d,v=lookup[j]
                return shift[v] if (a,r)==(c,d) and v in shift else roots[c,d,v]
            yield (*key,leaf.prefix,num),tuple(out),lift(hit),tuple(map(lift,compare))
    for key,spec,hit in ic.controls(s,roots,jobs(s)):
        if key[0]=='switch':
            a=key[1]//2
            spec=(('+rr','+rr'),)*a+spec[a:]
        yield key,spec,hit,()

def expanded(s,names,tree,roots):
    final=node(roots[s-1,2,()],0)
    for v in reversed(jobs(s)):
        final=node(len(names)+v,v%2,node(src(roots,v),1-v%2),final)
    return names+[v//2 for v in jobs(s)],graft(s,tree,roots,final)

def test(s,force=False,terms=False,flips=True,expected=None):
    names,roots,cuts=allocate(s,force)
    tr=make(s,roots,cuts)
    ic.verify(names,tr)
    if not force:
        left,rest,extra=price(s)
        assert len(names)==sum(left)+rest
        if expected is not None:
            assert expected==len(names)+extra
        assert all(roots[0,r,()]+1==sum(left[:r+1]) for r in range(3))
    ans=typed(s,names,tr,roots) if terms else None
    ids,final=expanded(s,names,tr,roots)
    seen={}
    stats=Counter()
    for key,spec,target,compare in cases(s,roots,cuts):
        if spec in seen:
            assert seen[spec]==(target,compare)
            stats["duplicates"]+=1
            continue
        seen[spec]=target,compare
        actual,steps=source_at(final,ids,spec)
        assert actual==target,(s,key,spec,target,actual,steps)
        stats['rows']+=1
        stats['steps']+=steps
        stats['longest']=max(stats['longest'],steps)
        if ans:
            assert response(ans,spec)==goal,(s,key,spec)
            stats['typed']+=1
        for j in compare:
            assert target<j,(key,target,j)
            if flips:
                assert source_at(final,ids,spec,(target,j))[0] is None,(s,key,spec,target,j)
                stats['reversals']+=1
    print(s,'forced-cut' if force else 'regular',len(names),'+',depth(3,2*s-1),'=',len(names)+depth(3,2*s-1),
          'intervals',len(cuts),dict(stats),flush=True)

if __name__=='__main__':
    test(2,force=True,terms=True)
    for s,val in enumerate((4,17,75,384,2125,11353),1):
        test(s,terms=s<=3,expected=val)
