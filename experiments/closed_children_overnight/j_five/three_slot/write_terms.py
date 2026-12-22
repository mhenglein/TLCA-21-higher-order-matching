"""Write typed packed lambda terms as postorder instructions to stdout.
Only the input's small argument subterms have lexical liveness annotations.
Set TLCA_DRAFT as in the main program. Pipe to the compiled packed_beta checker.
"""
from full_term import *
from array import array
import sys
from functools import lru_cache

ALL=2**32-1
ids={}
def var(v):
    assert v.head=='var'
    return ids.setdefault(v,len(ids)+1) # 0 reserved
def words(*v):
    array('I',v).tofile(sys.stdout.buffer)

@lru_cache(None)
def free(t):
    if t is b or t is g:return frozenset()
    if t.head=='var':return frozenset([var(t)])
    x,y=t.args
    if t.head=='app':return free(x)|free(y)
    return free(y)-{var(x)}

def send(t,live):
    data=array('I')
    def push(k,i=0,j=0,q=ALL):
        data.extend((k,i,j,q))
        return len(data)//4-1
    todo=[t]
    idx=[]
    while todo:
        t=todo.pop()
        if t is b:
            idx.append(push(3))
        elif t is g:
            idx.append(push(4))
        elif isinstance(t,tuple):
            v,x=t
            if v==0:
                a=idx.pop()
                f=idx.pop()
                q=ALL
                if live:
                    keep=free(x)
                    q=0 if not keep else next(iter(keep)) if len(keep)==1 else ALL
                idx.append(push(2,f,a,q))
            else:
                idx.append(push(1,v,idx.pop()))
        elif t.head=='var':
            idx.append(push(0,var(t)))
        elif t.head=='lam':
            v,x=t.args
            todo.extend(((var(v),None),x))
        else:
            assert t.head=='app'
            f,x=t.args
            todo.extend(((0,x),x,f))
    assert idx==[len(data)//4-1]
    words(idx[0]+1)
    data.tofile(sys.stdout.buffer)
    del data

if __name__=='__main__':
    m=Tail(6)
    cases=sample(m)
    cases['negative']=(('!l','-'),)+tuple(('-','-') for _ in range(5))
    if '--late' in sys.argv:cases={'late':cases['late']}
    ans=packed(m)
    depth,nodes=inspect(ans)
    assert depth==len(m.names)==15559
    print('depth',depth,'ground nodes',nodes,file=sys.stderr,flush=True)
    y,inner=ans.args
    spare,t=inner.args
    words(var(y),var(spare))
    send(t,False)
    for name,spec in sorted(cases.items(),key=lambda item:item[0]=='late'):
        u=encoder(3,[supply(t) for t in spec])
        validate(u,{b,g})
        assert order(u.ty)==4
        text=name.encode('ascii')
        words(len(text),int(name!='negative'))
        sys.stdout.buffer.write(text)
        send(u,True)
        free.cache_clear()
    words(0)
    sys.stdout.buffer.flush()
