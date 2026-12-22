"""Two small direct beta tests for the changed return comparisons."""
from three_slot import Tail,node,encode,source_at
from full_term import packed,inspect,beta
from types import SimpleNamespace
def at(t,path):
    for x in path:
        t=t[1+(x=='r')]
    return t
def change(t,path,edit):
    if not path:return edit(t)
    v,l,r=t
    if path[0]=='l':return v,change(l,path[1:],edit),r
    return v,l,change(r,path[1:],edit)
def got(m,t,spec):
    tmp=SimpleNamespace(names=m.names,tree=t)
    a=packed(tmp)
    assert inspect(a)[0]==len(m.names)
    return beta(a,spec)
def check():
    m=Tail(2)
    key,spec,i,compare=next(u for u in m.rows() if u[0][0]=='parent'
                           and u[0][2]=='lrrr' and u[0][-1]==1)
    assert spec==(('+rl','l+ll'),('+rr','!r'))
    path='lrrrlr'
    assert at(m.tree,path)[0]==(6,1)
    wrong=change(m.tree,path,lambda t:(t[0],t[2],t[1]))
    yes=got(m,m.tree,spec)
    no=got(m,wrong,spec)
    assert yes[0] and not no[0]
    print('s=2, parent',key,spec,'opposite direction',yes,'own direction',no)
    m=Tail(3)
    key,spec,i,compare=next(u for u in m.rows() if u[0][0]=='order' and u[0][-1] in u[0][3])
    assert (i,compare)==(27,(40,))
    path='lrlrr'
    assert at(m.tree,path)[0]==(27,0)
    # Any continuation of the selector suffices for this one row, since its head is the pin.
    stop=change(m.tree,path,lambda t:(t[0],None,None))
    miss=change(m.tree,path,lambda t:None)
    yes=got(m,m.tree,spec)
    immediate=got(m,stop,spec)
    no=got(m,miss,spec)
    assert yes[0] and immediate[0] and not no[0]
    print('s=3, order',key,spec,'guard, target',i,compare[0],
          'original',yes,'both children erased',immediate,'test erased',no)
if __name__=='__main__':check()
