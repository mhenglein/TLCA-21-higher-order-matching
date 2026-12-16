"""Bounded checks for tails.md. Python 3.9+ and local modules."""
from functools import lru_cache
from itertools import product

from insertion import observe, scan
from joint import B, C, H, T, W, Y
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from probes import apply
from rows import check_row, read
from shadows import finish
from source import codes, word


def supply(m,k,b,w,c):
    if k == 'D':
        return c(*([I]*m),w)
    if k == 'L':
        return c(*([I]*m),K(b))
    if k == 'G':
        return c(*([K(b)]*m),K(w(c(*([I]*(m+1))))))
    assert k in range(m)
    return c(*(K(w(b)) if i==k else K(b) for i in range(m+1)))


def probes():
    count = 0
    for m in (2,3,4):
        passed = set()
        stopped = {}
        for k in ['D','L','G',*range(m)]:
            def body(b,p,z,w):
                return supply(m,k,b,w,lam([S]*(m+1),lambda *v:word(rho,v,z)))
            tab = {}
            for rho in codes(m+1):
                ans = tab[rho] = observe(1,body)
                count += 1
                if k=='D':
                    expect = ((0,) if m in rho else (), 'I')
                elif k=='L':
                    expect = ((),'Z' if m in rho else 'I')
                elif not rho:
                    expect = ((),'I')
                elif k=='G':
                    expect = ((0,),'I') if rho[0]==m else ((),'Z')
                else:
                    expect = ((0,) if rho[0]==k else (), 'Z')
                assert ans==expect
                assert scan(tab,[('v',i) for i in rho],'I') == (
                    tuple(('w',j) for j in ans[0]),ans[1])
                if rho and ans[0] and not tab[rho[:-1]][0]:
                    if ans[1]=='I':
                        passed.add(rho[-1])
                    else:
                        stopped.setdefault(rho[-1],set()).add(k)
        assert passed=={m}
        assert stopped=={i:{i} for i in range(m)}
    print(count,'open probes and scans with 3, 4 and 5 slots')


def witness(m,n,shared=True,omit=None,shadow=True):
    y = arrow(S,arrow(*([S]*(m+1)+[o])),o)
    e_ty = arrow(*([S]*(m+n)+[o]))

    def root(*params):
        ys,e,z = params[:-2],params[-2],params[-1]

        def lower(j,v,ks):
            return [lam([o],lambda x,k=k:k(v(x))) if i>j else k
                    for i,k in enumerate(ks,1)]

        def go(j,l,a,ks):
            if j==0:
                return e(*a,*ks)
            if l==m:
                return go(j-1,0,a,ks)
            if (j,l)==omit:
                return go(j,l+1,a,ks)

            def body(*slots):
                new = a[:l]+[slots[l]]+a[l+1:]
                return go(j,l+1,new,lower(j,slots[-1],ks))
            return ys[j-1](a[l],lam([S]*(m+1),body))

        def last(u,v):
            a = lam([o],lambda x:u(v(x)))
            ks = [I]*(n-1)+[v if shadow else I]
            if not shared:
                return go(n-1,0,[a]*m,ks)
            if omit==(n-1,None):
                return go(n-2,0,[a]*m,ks)
            return ys[-1](a,lam([S]*(m+1),lambda *s:go(
                n-2,0,list(s[:-1]),lower(n-1,s[-1],ks))))
        return z(lam([S,S],last))
    return lam([y]*(n-1)+[e_ty,Y],root)


def origins(term):
    # Count ancestors through callback bodies of e in the actual syntax.
    args = []
    while term.head=='lam':
        v,term = term.args
        args.append(v)
    ys,e,z = args[:-2],args[-2],args[-1]
    count = 0
    while True:
        spine = []
        while term.head=='app':
            term,x = term.args
            spine.append(x)
        if term is e:
            return count
        assert term in ys or term is z
        count += 1
        term = spine[0]
        while term.head=='lam':
            _,term = term.args


def typed():
    tests = packed = 0
    for m,n in product((2,3,4),(2,3,4)):
        variants = [(True,None,True),(False,None,True),(True,None,False)]
        variants.extend((True,(j,l),True) for j in range(1,n-1) for l in range(m))
        variants.append((True,(n-1,None),True))
        for shared,omit,shadow in variants:
            x = witness(m,n,shared,omit,shadow)
            assert order(x.ty)==5 and order(J.ty)==4
            assert origins(x)==m*(n-2)+2+(0 if shared else m-1)-(omit is not None)
            rows = []
            bad = (omit[0] if omit else n if not shadow else None)
            for i in range(-m,n+1):  # q at 0, t at negative, s at positive
                def body(b,g,p):
                    def kind(j):
                        if not i:
                            return 'D'
                        if i<0:
                            return -i-1
                        return 'L' if i==j else 'G'

                    def observer(*a):
                        if not i:
                            return g(lam([o],lambda v:word(range(m+n),a,v)))
                        if i<0:
                            return a[-i-1](b)
                        return a[m+i-1](word(range(m),a,p))

                    cb = arrow(*([S]*(m+1)+[o]))
                    ys = [lam([S,cb],lambda w,c:supply(m,kind(j),b,w,c))
                          for j in range(1,n)]
                    mode = 'D' if not i else 'T' if i<0 else 'Q' if i==n else 'O'
                    return x(*ys,lam([S]*(m+n),observer),
                             lam([arrow(S,S,o)],lambda c:finish(mode,b,p,c)))
                row = read(body,i!=0)
                check_row(row,i!=bad)
                rows.append(row)
                tests += 1
            assert (normal(pack(rows))==normal(J)) == (bad is None)
            packed += 1
    print(tests, 'rows by two evaluators,',packed,'syntactic counts and packed J tests')



def covers(w,target):
    it = iter(w)
    return all(a in it for a in target)


@lru_cache(None)
def merge(a,b):
    # Joint prefix witnesses, allowing a shared position.
    if not a or not b:
        return {a+b}
    if a[0]==b[0]:
        return {a[0]+s for s in merge(a[1:],b[1:])}
    return ({a[0]+s for s in merge(a[1:],b)} |
            {b[0]+s for s in merge(a,b[1:])})


def backwards(start,rules,target):
    # Independent predecessor saturation for a single subword demand.
    todo = [target]
    keep = {target}
    for goal in todo:
        if goal not in keep:
            continue
        if covers(start,goal):
            return True
        for g,x,out,stop in rules:
            for i in range(len(goal)):
                for j in range(i+1,len(goal)+1):
                    if stop and j<len(goal) or not covers(x+out,goal[i:j]):
                        continue
                    for pre in merge(goal[:i],g):
                        w = pre+x+goal[j:]
                        if not any(covers(w,v) for v in keep):
                            keep = {v for v in keep if not covers(v,w)}
                            keep.add(w)
                            todo.append(w)
            assert len(todo)<2000
    return False


def blocks(start,rules,target):
    # Generate prefixes of block lists, remembering guard membership
    # by maximum matched prefix of each original request.
    guards = tuple(g for g,x,out,stop in rules)+(target,)

    def advance(q,alpha):
        def update(s):
            while s and s[0] in alpha:
                s = s[1:]
            return s
        return tuple(map(update,q))

    def transitions(q,seed):
        for a in seed:
            alpha = {a}
            while True:
                old = len(alpha)
                after = advance(q,alpha)
                for k,(g,x,out,stop) in enumerate(rules):
                    if not stop and x in alpha and not after[k]:
                        alpha.update(out)
                if len(alpha)==old:
                    break
            q = after
            yield q, frozenset(alpha)

    if not target:
        return True
    todo = list(transitions(guards,start))
    seen = set(todo)
    for q,last in todo:
        if not q[-1]:
            return True
        for k,(g,x,out,stop) in enumerate(rules):
            if stop and x in last and not q[k]:
                for node in transitions(q,out):
                    if node not in seen:
                        seen.add(node)
                        todo.append(node)
    return False


def word_tests():
    trials = hits = 0
    rulesets = [
        ('a',[('','a','b',1), ('a','b','c',0), ('ca','c','a',1)]),
        ('ab',[('b','a','c',0), ('a','b','ac',1), ('c','a','b',1)]),
        ('a',[('','a','b',1), ('a','b','c',1), ('b','c','a',1)]),
        ('c',[('cc','c','ab',0), ('ab','c','a',1)]),
        ('abc',[('c','b','a',1), ('b','b','a',0), ('c','c','b',1)]),
        ('ab',[('','a','cb',1),('bc','a','b',0),('cc','b','a',1)]),
    ]
    for start,rules in rulesets:
        direct = rules + [('',x,x,0) for x in 'abc']
        for n in range(5):
            for w in product('abc',repeat=n):
                target = ''.join(w)
                pred = backwards(start,direct,target)
                assert blocks(start,rules,target)==pred, (start,rules,target,pred)
                trials += 1
                hits += pred
    print(trials,'word comparisons with backward saturation,',hits,'positive')


def relabel():
    # One split line used on up to three ordinary tracks. Rightmost
    # projections may hide the parent on a reader needing a child.
    tests = gain = 0
    for cuts in product((2,4,6,8),repeat=3):
        def pos(x):
            interval = sum(c<x for c in set(cuts))
            return {i:interval for i,c in enumerate(cuts) if x<c}
        for end in (3,5,7,9):
            parent = pos(end)
            for child in range(1,end+1,2):
                label = pos(child)
                assert all(i in label and label[i]<=a for i,a in parent.items())
                assert all(min((v for v in (label.get(i),parent.get(i))
                               if v is not None),default=None)==label.get(i)
                           for i in range(3))
                tests += 1
                gain += len(label)>len(parent)
    print(tests,'split comparisons,',gain,'gain ordinary readers')


def tied_stop():
    # d:y f c=c f I. t,s use the identical A but different unary globals.
    rel = [v for v in product((B,T,H),repeat=3) if B in v or v==(T,)*3]
    for d,t,s in rel:
        assert (d,apply(t,B),apply(s,B)) in rel and (T,B,B) in rel
    assert (T,H,H) not in rel
    assert (T,H,B) in rel and (T,B,H) in rel
    for use_v in (True,False):
        x = lam([W,arrow(S,o),S,S],lambda y,e,v,w:
                y(v if use_v else w,lam([S,S],lambda u,a:e(u))))
        rows = []
        for i in 'Dts':
            def body(b,g,p):
                y = lam([S,C],lambda f,c:c(f,I) if i=='D' else c(K(f(b)),K(b)))
                e = lam([S],lambda u:g(lam([o],lambda w:u(w))) if i=='D' else u(b))
                return x(y,e,I if i=='D' else K(p if i=='t' else b),
                            I if i=='D' else K(p if i=='s' else b))
            row = read(body,i!='D')
            check_row(row,i=='D' or (i=='t')==use_v)
            rows.append(row)
        assert order(x.ty)==5 and normal(pack(rows))!=normal(J)
    print('shared stop: 20 relation cases and each unilateral filling')


if __name__=='__main__':
    probes()
    typed()
    word_tests()
    relabel()
    tied_stop()
