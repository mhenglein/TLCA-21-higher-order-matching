"""Read the draft scripts from this checkout or a TLCA_DRAFT checkout."""
import os,sys
from pathlib import Path
srcdir=Path(os.environ.get('TLCA_DRAFT',Path(__file__).resolve().parents[4]))/'experiments/closed_children_overnight/j_five'
sys.path.insert(0,str(srcdir))
from both_orders import (P,b,book,cost,depth,encoder,g,graft,iterative,jobs,lam,node,o,
                         order,recover,row,series,src,ty,validate,source_at,supply)
from bounded_returns import normal,I
import both_cut_orders as ic

def typed(s,names,tree,roots):
    m=3
    mark=object()
    tr=graft(s,tree,roots,mark)
    def term(y, spare):
        def write(fs,v):
            if v is mark:
                def step(j):
                    child=fs[src(roots,j)][1-j%2](spare,spare)
                    return j//2, lambda pair,tail: pair[j%2](child,tail)
                end=fs[roots[s-1,2,()]][0](spare,spare)
                return series(m,y,spare,[step(j) for j in jobs(s)],end)
            if v is None:
                return spare
            (idx,j),left,right=v
            return fs[idx][j](write(fs,left),write(fs,right))
        def alloc(fs):
            if len(fs)==len(names):
                return write(fs,tr)
            code=book(m)[names[len(fs)]]
            return y(lam([P]*m,lambda *vs:recover(m,vs,code,lambda ab:alloc(fs+(ab,)),spare)))
        return alloc(())
    ans=lam([ty(m),o],term)
    validate(ans,set())
    assert order(ans.ty)==5 and cost(ans)==len(names)+depth(m,len(jobs(s)))
    return ans

goal=normal(row(g(I),0))
def response(ans,spec,full=True):
    u=encoder(3,[supply(t) for t in spec])
    validate(u,{b,g})
    assert order(u.ty)==4
    closed=row(ans(u,b),0)
    ok=iterative(closed,2_000_000)
    if full:
        got=normal(closed)
        assert ok==(got==goal)
        return got
    return ok

def inside(tree,path):
    for d in path:
        tree=tree[1 if d=='L' else 2]
    return tree

def substitute(tree,path,replacement):
    if not path:
        return replacement
    v,l,r=tree
    if path[0]=='L':
        return v,substitute(l,path[1:],replacement),r
    return v,l,substitute(r,path[1:],replacement)

def test():
    s=2
    names,roots,cuts=ic.allocate(s,ic.divide)
    tr=ic.make_tree(s,roots,cuts)
    old=[(key,spec) for key,spec,*_ in ic.cases(s,roots,cuts)]
    assert len(old)==74 and len(set(v for _,v in old))==74
    q,i,k=[roots[0,r,()] for r in range(3)]
    before=typed(s,names,tr,roots)
    assert cost(before)==17
    for key,spec in old:
        assert response(before,spec)==goal,key
    # S=YX on 1, S=X on 2. In each case copy only the left child to the unused right.
    for r,path,slot,new in [(1,'LRLLL',(i,1),(('+lr','!r'),('+ll','+ll'))),
                             (2,'RLRLRR',(k,0),(('+rr','+lr'),('+lr','!r')))]:
        pos,L,R=inside(tr,path)
        assert pos==slot and R is None and L is not None
        mod=substitute(tr,path,(pos,L,L))
        ic.verify(names,mod)
        after=typed(s,names,mod,roots)
        assert new not in [v for _,v in old]
        for key,spec in old:
            assert response(after,spec)==goal,key
        miss=response(before,new)
        hit=response(after,new)
        assert miss==normal(row(g(lam([o],lambda _: b)),0)) and hit==goal
        print('s=2, r=',r,'first 74 rows equal to g(id) on both, costs',cost(before),cost(after),
              'new separated',new,miss[1],hit[1])
if __name__=='__main__': test()
