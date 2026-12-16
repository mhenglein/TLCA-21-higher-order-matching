"""Finite checks for protect.md. Python 3.9+, local modules only."""
from itertools import product
from random import Random

from blocks import probes, y
from insertion import insert, observe, operation, scan
from joint import B, CS, H, T, C, W, Y, higher, val
from probes import apply
from replay import I, J, K, S, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, reduced, word


def subsets(s):
    return {frozenset(i for i,flag in zip(s,flags) if flag)
            for flags in product((0,1),repeat=len(s))}


def readers(words,a):
    return frozenset(i for i,w in enumerate(words) if a in w)


def supports(words):
    return {readers(words,a) for a in set().union(*words)}


def vertex(rows):
    return tuple(e for w,e in rows), frozenset(supports([w for w,e in rows]) |
                                               {frozenset(range(len(rows)))})


def abstract_step(node, kinds, seqs):
    ends, old = node
    for a in set().union(*seqs):
        mask = readers(seqs,a)
        if set().union(*(s for s in old if s <= mask)) != mask:
            return
    outputs, new, cuts = [], [], set()
    for i,(e,k,seq) in enumerate(zip(ends,kinds,seqs)):
        out,last = scan(TABS[k],[('v',j) for j in seq],'old')
        outputs.append(out)
        new.append(e if last=='old' else last)
        if last!='old':
            cuts.add(i)
    choices = supports(outputs) | {frozenset(range(len(ends)))}
    for s in old:
        choices.update(s - lose for lose in subsets(s & cuts) if s - lose)
    return tuple(new),frozenset(choices)


def accept(node,gates):
    ends, family = node
    for a in subsets(range(len(ends))):
        if any(e=='Z' and i not in a for i,e in enumerate(ends)):
            continue
        if all(any(i in s and g[i]=='H' and all(g[j]!='Z' for j in s-a)
                   for s in family for g in gates) for i in a):
            return True
    return False


def graph(start, ops, gates):
    # No limit on live steps for this necessary test.
    todo = [start]
    seen = set(todo)
    while todo:
        node = todo.pop()
        if accept(node,gates):
            return True
        for kinds in ops:
            for seqs in product(codes(2),repeat=len(kinds)):
                nxt = abstract_step(node,kinds,seqs)
                if nxt and nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
    return False


def inclusion():
    rng = Random(23056)
    count = clip = 0
    for r in range(1,5):
        for _ in range(600):
            rows = [(('f',)+rng.choice(codes(3)),rng.choice('HZ')) for i in range(r)]
            ks = [rng.choice(tuple(TABS)) for i in range(r)]
            choices = {x:rng.choice(codes(2)) for x in ('f',0,1,2)}
            seqs = [reduced(i for a in w for i in choices[a]) for w,e in rows]
            abstract = abstract_step(vertex(rows),ks,seqs)
            actual = vertex(insert(rows,ks,choices,TABS,'fresh'))
            assert actual[0]==abstract[0] and actual[1] <= abstract[1]
            count += 1
            clip += actual[1] != abstract[1]
    print(count,'support inclusions,',clip,'strict')


def protected():
    # V in the older scripts is D here.
    cases = ('VV','VQ','QV','QQ','AQ')
    count = 0
    for t,s in cases:
        for x,z in product(codes(2),repeat=2):
            if not set(x)<=set(z):
                continue
            ws,e = TABS[s][z]
            if e!='I':
                continue
            wt,e = TABS[t][x]
            assert e!='H' and set(wt)<=set(ws)
            count += 1
    n = 0
    # Each possible support family for t,s. A reader at the common
    # front is compulsory. Supply every gate consistent with section 4.
    gates = [g for g in product('ZIH',repeat=2)
             if g[1]!='H' and (g[0]!='H' or g[1]=='Z')]
    for ends in product('ZH',repeat=2):
        for extra in subsets([frozenset([0]),frozenset([1])]):
            family = extra | {frozenset([0,1])}
            expected = ends[1]=='H' and (ends[0]=='H' or {0} in family)
            assert graph((ends,family),cases,gates)==expected
            n += 1
    print(count,'passing pairs,',n,'complete support searches')
    # Section 6 deliberately loses the order. Neither track has a
    # private name, but the one abstract transition accepts.
    start = vertex([(('a','c'),'Z'),(('a','c'),'H')])
    assert not accept(start,['II'])
    assert abstract_step(start,'XE',[(0,1),(1,0)])[0]==('H','H')
    assert graph(start,['XE'],['II'])
    assert not any(abstract_step(start,'XE',[s,s])[0]==('H','H')
                   for s in codes(2))


def arrow(domain):
    # Unary relation lifted on the indicated number of inputs.
    xs = [u for u in product((B,H),repeat=domain) if not all(u)]
    return [f for f in product((B,T,H),repeat=domain)
            if all(not all(map(apply,f,u)) for u in xs)]


def before(c,a,b):
    outer,pin = c
    args = (a,b)
    if any(args[i]!=T for i in outer):
        return next(args[i] for i in outer if args[i]!=T)
    return int(pin>=0 and all(args[i]==T for i in range(2) if pin>>i & 1))


def related_callbacks():
    pair,triple = arrow(2),arrow(3)
    roots = [f for f in triple
             if (B if f[0]==H else f[0],f[2]) in pair]
    assert len(roots)==19
    assert (T,H,B) in roots  # v
    assert not any(a[0]==b[0]==T and apply(a[1],apply(b[1],B)) and
                   apply(b[2],apply(a[2],H)) for a,b in product(roots,repeat=2))
    # c_q consists of a reduced outer word followed by b or a g call.
    # Beneath g only the set of slots required to transmit x matters.
    cqs = [(w,pin) for w,end in CS if end==B for pin in range(-1,4)]
    assert len(cqs)==25 and len(CS)==10

    def masks(inputs, before_set=False):
        def col(items, j, fun):
            return {c:sum(fun(c,a[j],b[j])<<i for i,(a,b) in
                          enumerate(product(inputs,repeat=2))) for c in items}
        return [col(cqs,0,before) if not j and before_set else col(CS,j,val)
                for j in range(len(inputs[0]))]

    m,n = masks(pair)
    u,v,w = masks(triple)
    p,q,r = masks(roots,True)
    count = ct = cp = 0
    for d,s in product(CS,repeat=2):
        if m[d] & n[s]:
            continue
        for a,b in pair:
            assert not (val(d,a,T) and val(s,B,val(s,b,T)))
            cp += 1
    for d,t,s in product(CS,repeat=3):
        if u[d] & v[t] & w[s]:
            continue
        for a,b,c in triple:
            assert not (val(d,a,T) and val(t,val(t,T,apply(b,B)),B)
                        and val(s,B,val(s,c,T)))
            ct += 1
    for d,t,s in product(cqs,CS,CS):
        a = d[0],B
        if m[a] & n[s] or u[a] & v[t] & w[s] or p[d] & q[t] & r[s]:
            continue
        for f,g,h in roots:
            assert not (before(d,f,T) and val(t,val(t,T,apply(g,B)),B)
                        and val(s,B,val(s,h,T)))
            count += 1
    assert ct and cp and count
    print(count,'root and',cp,ct,'child checks on related arguments')


def typed():
    n = 0
    for turn in (False,True):
        for good in (False,True):
            if turn:
                x = lam([Y,C,o],lambda head,e,h:head(e))
            else:
                x = lam([W,C,S,o],lambda head,e,v,h:e(v,I) if good else head(v,e))
            assert order(x.ty)==5 and order(J.ty)==4
            rows = []
            for i in range(3):
                def body(b,g,p):
                    def source(u,w):
                        if not i:
                            return g(lam([o],lambda z:u(w(z))))
                        if i==1:
                            return u(w(b))
                        if turn:
                            return w(u(p)) if good else u(w(p))
                        return w(p) if good else w(u(p))

                    e = lam([S,S],source)
                    if turn:
                        return x(higher('DAL'[i],b,p),e,p)
                    head = (lam([S,C],lambda f,c:operation('A',b,p,f,c))
                            if i==1 else y('VAQ'[i],b))
                    return x(head,e,(I,K(p),K(b))[i],p)
                row = read(body,i!=0)
                check_row(row,good or i!=2)
                rows.append(row)
                n += 1
            assert (normal(pack(rows))==normal(J))==good
    print(n,'typed rows and four packed products')


if __name__=='__main__':
    TABS = probes()
    TABS['X'] = {rho:observe(0,lambda b,p,z:higher('A',b,p)(
        lam([S,S],lambda *v:word(rho,v,z)))) for rho in codes(2)}
    inclusion()
    protected()
    related_callbacks()
    typed()
