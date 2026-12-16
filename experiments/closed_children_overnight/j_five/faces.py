"""Examples and finite checks for faces.md. No third-party dependencies."""
from itertools import combinations, permutations, product
from random import Random

from insertion import observe
from joint import C
from lists import comp
from replay import I, J, S, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, word
from turns import Y, extends


def classify(rows,extra):
    """Rows are first emissions at one site. Extra records other readings."""
    rows=tuple(map(tuple,rows))
    if extends(rows):
        return 'flat',()
    full=set(rows[0]).intersection(*rows[1:])
    free=full-extra
    common=[tuple(x for x in row if x in free) for row in rows]
    if len(set(common))>1:
        for a,b in combinations(sorted(free),2):
            wins=[r.index(a)<r.index(b) for r in rows]
            if len(set(wins))>1:
                return 'split',tuple(wins)
        raise AssertionError
    def gaps(row):
        ans=[[]]
        for x in row:
            if x in free:
                ans.append([])
            else:
                ans[-1].append(x)
        return tuple(map(tuple,ans))
    pieces=tuple(map(gaps,rows))
    if any(set(face[0]).intersection(*face[1:]) for face in zip(*pieces)):
        return 'obstruction',()
    return 'gaps',(common[0],pieces)


def recover(rows,keys,pieces):
    """Each face uses a full firing. Unselected occurrences are still present."""
    for r,sub in zip(rows,pieces):
        line=[]
        suffix=[]
        for j,part in enumerate(sub):
            if any(parts[j] for parts in pieces):
                if j<len(keys):
                    i=r.index(keys[j])
                    line.extend(x for x in r[:i] if x not in keys)
                    suffix[:0]=[x for x in r[i+1:] if x not in keys]
                else:
                    line.extend(x for x in r if x not in keys)
            if j<len(keys):
                line.append(keys[j])
        assert tuple(dict.fromkeys(line+suffix))==r


def check_class():
    stats={}
    for rows in product(codes(3),repeat=3):
        full=set(rows[0]).intersection(*rows[1:])
        for bits in product([0,1],repeat=len(full)):
            extra={x for x,k in zip(sorted(full),bits) if k}
            case,data=classify(rows,extra)
            stats[case]=stats.get(case,0)+1
            if case=='split':
                assert any(data) and not all(data)
            elif case=='gaps':
                keys,pieces=data
                for face in zip(*pieces):
                    assert not set(face[0]).intersection(*face[1:])
                recover(rows,keys,pieces)
            elif case=='obstruction':
                assert extra
    assert classify(('ab','bc','ca'),set())[0]=='gaps'
    assert classify(('akb','bka'),set('ab'))[0]=='gaps'
    assert classify(('ab','ba'),set())[0]=='split'
    assert classify(('ab','ba'),set('ab'))[0]=='obstruction'
    print('three-reader tests',stats)


def apply(x,t,b,z,values,g=None):
    def body(a,k,c,f):
        if t=='h':
            return f(comp([a,c]),I)
        return f(I,comp([c,k,a] if t=='s' else [a,k,c]))
    def entry(u,v):
        if t=='q':
            return g(lam([o],lambda p:u(v(p))))
        return u(z) if t=='h' else v(z)
    return x(lam([S,S,S,C],body),lam([S,S],entry),*values)


def term(path,other):
    """Left i opens a tail. Right i reads it without opening a new one."""
    n=len(path)
    assert sorted(other)==list(range(n))
    assert all(path.index(i)<path.index(~i) for i in range(n//2))
    def start(y,e,*letters):
        def gen(i,us,vs):
            def segment(j):
                stop=next((h for h in range(j,n) if path[h]>=0),n-1)
                return comp([vs[h] for h in range(j,stop+1)])
            if i<0:
                left=comp([us[h] for h in range(n,2*n)]+[us[h] for h in range(n)])
                right=comp([segment(0)]+[vs[h] for h in range(n,2*n)])
                return e(left,right)
            if i>=n:
                a,k,c=letters[other[i-n]],I,I
            else:
                key=path[i] if path[i]>=0 else ~path[i]
                a,c=letters[2*key:2*key+2]
                k=segment(i+1) if path[i]>=0 else I
            return y(a,k,c,lam([S,S],lambda u,v:gen(i-1,{**us,i:u},{**vs,i:v})))
        return gen(2*n-1,{},{})
    return lam([Y,C]+[S]*n,start)


def split():
    # Both extreme letters are free if we remove the h row. Substitute
    # different orders of the same names into the two opposing slots.
    total=0
    for n in range(1,6):
        for perm in permutations(range(n)):
            x=lam([Y,C]+[S]*n,lambda y,e,*xs:
                  y(comp(xs),I,comp([xs[j] for j in perm]),
                    lam([S,S],lambda u,v:e(I,v))))
            assert order(x.ty)==5
            for t,w in [('t',tuple(range(n))),('s',perm)]:
                assert observe(n,lambda b,p,z,*vs:apply(x,t,b,z,vs))==(w,'I')
            total+=1
    # Two new readings x on t,s using a,b at this site. Each of a,b
    # also occurs on an outside reader where x must remain absent.
    for source in [set('a'),set('b'),set('ab')]:
        assert any(source.intersection(row) for row in ['a','b'])
    # Replacing the continuation by I on the first copy would expose
    # b before the intervening position k on t and a before k on s.
    for first in ['ab','ba']:
        naive=''.join(dict.fromkeys(first+'k'+first))
        assert naive!=first[0]+'k'+first[1]
    print(total,'typed splits, two failed edits')


def typed():
    assert order(C)==3 and order(Y)==4 and order(J.ty)==4
    # For these tables the only conflict is akb / bka at 2. Check all
    # orders and subsets of readers, including alternative first sites.
    tabs={}
    for t in 'qtsh':
        def probe(rho):
            def body(b,p,z,a,k,c):
                x=lam([Y,C,S,S,S],lambda y,e,a,k,c:
                      y(a,k,c,lam([S,S],lambda *vs:word(rho,vs,z))))
                return apply(x,t,b,z,[a,k,c],lam([S],lambda u:b))
            result,end=observe(3,body)
            assert end=='I'
            return ''.join('akb'[v] for v in result)
        tabs[t]=[probe(rho) for rho in codes(2)]
    assert tabs==dict(q=['','','akb','akb','akb'],t=['','','akb','akb','akb'],
                      s=['','','bka','bka','bka'],h=['','ab','','ab','ab'])
    tests=0
    for idx in (0,1):
        for subset in product([0,1],repeat=3):
            for used in product(range(5),repeat=3):
                rows=[]
                extra=set()
                for t,j,at in zip('tsh',used,subset):
                    use=idx in codes(2)[j] and at and (idx==0)==(t=='h')
                    if at:
                        rows.append(tabs[t][j] if use else '')
                    if not use:
                        extra.update(tabs[t][j])
                if rows:
                    assert classify(rows,extra)[0]!='obstruction',(rows,extra,idx,used,subset)
                    tests+=1
    print('20 typed probes,',tests,'local choices')

    rng=Random(211218)
    paths=reads=closed=packed=0
    for k in range(1,7):
        items=tuple(range(k))+tuple(~i for i in range(k))
        if k<=3:
            family=[p for p in permutations(items) if all(p.index(i)<p.index(~i)
                                                          for i in range(k))]
        else:
            family=[]
            for _ in range(60):
                ls=rng.sample(items,len(items))
                for i in range(k):
                    a,b=ls.index(i),ls.index(~i)
                    if a>b:
                        ls[a],ls[b]=ls[b],ls[a]
                family.append(tuple(ls))
        for j,seq in enumerate(family):
            n=2*k
            for other in (tuple(reversed(range(n))),tuple(rng.sample(range(n),n))):
                x=term(seq,other)
                assert order(x.ty)==5
                t=tuple(2*i if i>=0 else 2*(~i)+1 for i in seq)
                s=tuple(h^1 for h in t)
                for name,w in zip('tsh',(t,s,other)):
                    got=observe(n,lambda b,p,z,*vs:apply(x,name,b,z,vs))
                    assert got==(w,'I'),(seq,name,w,got)
                    reads+=1
                paths+=1
                if j%15==0:
                    rows=[]
                    for name in 'qtsh':
                        row=read(lambda b,g,p:apply(x,name,b,p,[I]*n,g),name!='q')
                        check_row(row,True)
                        rows.append(row)
                    assert normal(pack(rows))==normal(J)
                    closed+=len(rows)
                    packed+=1
    print(paths,'terms,',reads,'open words,',closed,
          'closed rows,',packed,'packed J equations')


if __name__=='__main__':
    check_class()
    split()
    typed()
