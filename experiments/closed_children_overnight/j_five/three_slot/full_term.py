"""Independent check on the packed lambda term, without opening it at free names.
No use here of source_at, source positions, a virtual-block evaluator, or decoded execution.
Input from three_slot.py. Direct Python execution checks the root and switch cases. Feed the larger
sample to the compacting evaluator using write_terms.py and packed_beta.cc.
"""
import gc
import time
from three_slot import Tail,book,P,o,ty,b,g,Term,validate,order,encoder,supply
from both_codes import unused

def bind(v,t):
    return Term((v.ty,t.ty),'lam',v,t)

def packed(model):
    # Build one fully written answer. The first physical slot is the outermost call.
    y=Term(ty(3),'var')
    spare=Term(o,'var')
    slots=[tuple(Term(P,'var')for _ in range(3)) for _ in model.names]
    def emit(t):
        if t is None:return spare
        (i,j),l,r=t
        code=book(3)[model.names[i]]
        return slots[i][unused(3,(1,),code)[j]](emit(l),emit(r))
    t=emit(model.tree)
    for i,fields in reversed(list(enumerate(slots))):
        code=book(3)[model.names[i]]
        root=code[()]
        left=code[(0,)]
        other=3-left-root
        k=fields[other]
        off=fields[left](k(spare,spare),k(spare,spare))
        t=fields[root](off,t)
        for v in reversed(fields):t=bind(v,t)
        t=y(t)
    return bind(y,bind(spare,t))

def inspect(ans):
    """Judgments for long beta-normal terms. Count actual Y applications on the longest path."""
    y=ans.args[0]
    assert order(ans.ty)==5 and ans.ty==(ty(3),(o,o))
    live=set()
    todo=[(ans,0)]
    depth=nodes=0
    while todo:
        t,d=todo.pop()
        if d==-1:
            live.remove(t)
            continue
        while t.ty!=o:
            assert t.head=='lam'
            v,s=t.args
            assert v.head=='var' and not v.args and v not in live and t.ty==(v.ty,s.ty)
            live.add(v)
            todo.append((v,-1))
            t=s
        args=[]
        while t.head=='app':
            f,x=t.args
            assert f.ty==(x.ty,t.ty)
            args.append(x)
            t=f
        assert t in live and t.head=='var'
        d+=t is y
        depth=max(d,depth)
        nodes+=1
        for x in args:
            todo.append((x,d))
    assert not live
    return depth,nodes

def beta(ans,spec,limit=5_000_000_000):
    """Krivine reduction to g, then to a fresh rigid p. Count every app/lam/var step.
    Each environment is a linked immutable list. Two outer substitutions are fixed.
    The two rigid names b,g are those of the open ground comparison, before shift.
    """
    u=encoder(3,[supply(t) for t in spec])
    validate(u,{b,g})
    assert order(u.ty)==4
    y,inner=ans.args
    spare,t=inner.args
    env=None
    args=[]
    observed=False
    pin=Term(o,'var')
    for step in range(1,limit+1):
        if t.head=='app':
            t,x=t.args
            args.append((x,env))
        elif t.head=='lam':
            v,t=t.args
            env=(v,args.pop(),env)
        elif t is y:
            t,env=u,None
        elif t is g:
            if observed:return False,step
            assert len(args)==1
            observed=True
            t,env=args.pop()
            args.append((pin,None))
        elif t is b or t is spare or t is pin:
            assert not args
            return observed and t is pin,step
        else:
            assert t.head=='var'
            p=env
            while p[0] is not t:
                p=p[2]
            t,env=p[1]
    raise RuntimeError('step budget')

def sample(model):
    hits={}
    for key,spec,i,_ in model.rows():
        tag=key[0]
        if tag in ('main','mark','protect'):
            hits[str(key)]=spec
            continue
        if tag=='witness' and not key[2]:
            hits['root']=spec
        if tag=='witness' and len(key[3])>=3 and 'multi-bit' not in hits:
            hits['multi-bit']=spec
        if tag=='parent' and 'parent' not in hits and key[2].startswith('llrr') and key[-1]==11:
            hits['parent']=spec
        if tag in ('late','self','order') and tag not in hits and key[2].startswith('ll'):
            hits[tag]=spec
        if tag=='order' and key[-1] in key[3] and 'early-return' not in hits and key[2].count('l')<=6:
            hits['early-return']=spec
        if tag=='parent' and 'split-pair' not in hits and key[2].count('l')<=5:
            a,h=key[1:3]
            if a.index(a[h.rfind('l')]^1)>key[-1]:
                hits['split-pair']=spec
        if tag=='witness' and len(key[1])==11:
            h,reads=key[2:4]
            at8=[k for k,(d,t) in reads.items() if t==8]
            if len(at8)>=2 and h.startswith('lrrlllrrr'):
                hits.setdefault('quartet-35-right',spec)
            if len(at8)>=2 and h.startswith('lrrllllll'):
                hits.setdefault('quartet-36-left',spec)
            if h.startswith('rlr') and 0 in reads and reads[0][1]==3:
                hits.setdefault('replacement-of-skip',spec)
    assert 'quartet-35-right' in hits and 'quartet-36-left' in hits and 'replacement-of-skip' in hits
    return hits

if __name__=='__main__':
    m=Tail(6)
    cases=sample(m)
    print('sample',list(cases),flush=True)
    ans=packed(m)
    depth,nodes=inspect(ans)
    print('depth',depth,'ground nodes',nodes,flush=True)
    assert depth==len(m.names)==15559
    del m
    gc.collect()
    gc.disable()
    for name,spec in sorted(cases.items(),key=lambda item:item[0]=='late'):
        if name!='root' and not name.startswith('('):continue
        start=time.monotonic()
        positive,steps=beta(ans,spec)
        print(name,positive,steps,round(time.monotonic()-start,2),'s',spec,flush=True)
        assert positive
    bad=(('!l','-'),)+tuple(('-','-') for _ in range(5))
    positive,steps=beta(ans,bad)
    assert not positive
    print('deliberately failing control',positive,steps,flush=True)
