"""Checks of the local copying argument in copies.md. No external packages."""
from itertools import permutations, product

from insertion import observe
from joint import C, CS, val
from one import B, H, T
from probes import apply
from lists import comp
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, word
from turns import Y

# The supply can call the callback again from an argument of that callback.
# On closed t rows we use p at the site where the dark entry uses b.
def supply(track, b, pin):
    def body(a, f, w, c):
        if track == 'd':
            return c(I, lam([o], lambda x: f(a(w(x)))))
        if track == 't':
            return c(lam([o], lambda x: c(I, K(f(a(w(pin)))))), K(b))
        if track == 'l':
            return c(I,K(b))
        assert track == 's'
        return c(K(b), lam([o], lambda x: c(f, lam([o], lambda z: w(a(z))))))
    return lam([S,S,S,C], body)


def check_probes():
    tab = {'d': ['','', 'faw','faw','faw'],
           't': ['','', '!', 'faw!', '!'],
           's': ['','!', 'wa', '!', 'waf'],
           'l': ['','', '!', '!', '!']}
    assert codes(2) == [(),(0,),(1,),(0,1),(1,0)]
    n = 0
    for t in tab:
        for i, rho in enumerate(codes(2)):
            for live in (False, True):
                vs, end = observe(3, lambda b,p,z,a,f,w:
                                  supply(t,b,p if live else b)(a,f,w,
                                      lam([S,S], lambda *xs: word(rho,xs,z))))
                ls = ''.join("afw"[j] for j in vs)
                assert ls + ('!' if end != 'I' else '') == tab[t][i]
                assert (end == 'H') == (live and t == "t" and rho == (0,1))
                n += 1
    print(n, "typed probes")


def witness(parent, copies):
    """Anchor A_0, then F_i,A_i in pairs. The open variables are S-valued."""
    n = len(parent)-1
    assert parent[0] is None and all(0 <= parent[i] < i for i in range(1,n+1))

    def root(y, e, *values):
        def lower(i, mark, pending):
            a = [values[2*i]]+[pending[k] for k in range(i+1,n+1) if parent[k]==i]
            if i in copies:
                a.append(mark)
            if not i:
                return e(comp(a), mark)
            def body(u, v):
                return lower(i-1, v, {**pending, i:u})
            return y(comp(a), values[2*i-1], mark, lam([S,S],body))
        return lower(n,values[-1],{})
    return lam([Y,C]+[S]*(2*n+2),root)


def execute(x,t,b,z,values,g=None,pin=None):
    def before(a,m):
        return g(lam([o],lambda p:a(m(p))))
    def inside(a,m):
        if t == 'l':
            return a(z)
        return a(m(z)) if t == 't' else m(a(z))
    e = lam([S,S], before if t == 'd' else inside)
    return x(supply(t,b,b if pin is None else pin),e,*values)


def check_rows(x,n):
    rows=[]
    for t in "dtsl":
        def body(b,g,p):
            return execute(x,t,b,p if t in 'sl' else b,[I]*(2*n+2),g,p)
        row=read(body,t!='d')
        check_row(row,True)
        rows.append(row)
    assert normal(pack(rows)) == normal(J)
    return len(rows)


def typed():
    total = readings = rows = packed = 0
    assert order(Y)==4 and order(C)==3 and order(J.ty)==4
    for n in range(1,6):
        end=2*n+1
        for p in product([None],*(range(i) for i in range(1,n+1))):
            original = (tuple(range(end+1)), 'Z')
            s = [end]
            for i in reversed(range(n+1)):
                s.append(2*i)
                s.extend(2*k-1 for k in range(i+1,n+1) if p[k]==i)
            family=[set(),{1},set(range(1,n+1))]
            if n == 1:
                family.pop()
            for copies in family:
                x = witness(p,copies)
                assert order(x.ty)==5
                for track,wanted in [('t',original), ('s',(tuple(s),'I')), ('l',((0,),'I'))]:
                    got=observe(end+1, lambda b,pin,z,*vs: execute(x,track,b,z,vs))
                    assert got==wanted, (p,track,copies,got,wanted)
                    readings+=1
                total+=1
                if n<=3 or all(p[i]==i-1 for i in range(1,n+1)):
                    rows+=check_rows(x,n)
                    packed+=1
    print(total,"typed terms,",readings,"open readings,",rows,
          "closed rows by two evaluators,",packed,"packed equations at J")


def edit(row, mapping):
    """Return each surviving name with its site of origin and source letter."""
    result = {}
    for site,x in row:
        for y in mapping.get(x,x):
            result.setdefault(y,(site,x))
    return result


def safe(rows, mapping, clips):
    answers=[]
    for row,clip in zip(rows,clips):
        ans=edit(row,mapping)
        target=tuple(row)
        visible=tuple((k,y) for y,(k,_) in ans.items())
        if (visible[:len(row)] if clip else visible) != target:
            return None
        answers.append(ans)
    return answers


def layouts():
    # The table permits one full event at a 2-placement. The t reader
    # can be clipped after f, a or w. The ordinary s reading is wa and
    # can also be clipped. On s a separate 1 may emit f after wa.
    # Use distinct integers for the two possible sites of the 2 and
    # an outside site for f at the 1. Allow the s suffix to be absent.
    options=[((),False,False)]
    for k in [0,1]:
        for names in ['f','fa','faw']:
            options.append((tuple((k,j) for j in names),True,True))
        for names in ['w','wa']:
            options.append((tuple((k,j) for j in names),True,False))
        options.append((((k,'w'),(k,'a')),False,False))
        options.append((((k,'w'),(k,'a'),(2,'f')),False,False))
    stable = mixed = split = new = 0
    for data in product(options,repeat=4):
        rows,clips,stops=zip(*data)
        sets = [{i for i,row in enumerate(rows) if row and row[0][0]==k} for k in [0,1]]
        labels = [set(row[-1][1] for row,c in zip(rows,clips) if c and row[0][0]==k)
                  for k in [0,1]]
        if any(len(xs)>1 or any(w not in [v for j,v in rows[i] if j==k]
                                 for w in xs for i in sets[k]) for k,xs in enumerate(labels)):
            continue
        stable+=1
        conflicts=set()
        for k,ws in enumerate(labels):
            if not ws:
                continue
            w=next(iter(ws))
            exposed=[[v for j,v in rows[i] if j==k] for i in sets[k]]
            left=set().union(*(v[:v.index(w)] for v in exposed))
            right=set().union(*(v[v.index(w)+1:] for v in exposed))
            if left & right:
                conflicts.add(k)
        if not conflicts:
            continue
        mixed+=1
        ans=safe(rows,{'a':'aw'},clips)
        assert ans is not None
        for k in conflicts:
            group=sets[k]
            assert any(stops[i] for i in group)
            assert labels[k] == {'w'}
            source={i:ans[i]['w'] for i in group}
            assert set(source.values())=={(k,'w'),(k,'a')}
            split+=1
        new+=sum(len(y)>len(x) for x,y in zip(rows,ans))
    assert new and split>=mixed>0
    print(stable,"stable layouts,",mixed,"with conflict,",split,"sites split,",
          new,"prefix clips needed")


def substitutions():
    # Exhaust the small postprocessing test. Last site in the first row
    # is marked. A new earlier occurrence at a different site is rejected.
    def separates(rows):
        m=[''.join(x) for k in range(4) for x in permutations('vaw',k)]
        for vs in product(m,repeat=3):
            ans=safe(rows,dict(zip("vaw",vs)),[True,False,False])
            if ans and ans[0]['w']!=ans[1]['w']:
                return vs
        return None
    stop=((0,'a'),(0,'w'))
    cont=((0,'w'),(0,'a'))
    assert separates([stop,cont,()])
    # An intervening outside reading of a cannot introduce w too.
    assert not separates([stop,cont,((1,'a'),)])
    assert separates([stop,cont,((1,'w'),(2,'a'))])
    print("three exhaustive copying tests with an outside reader")


def no_shortcut():
    # Unary triples preserving "not all hit". Enumerate the related
    # callback triples extensionally, using all ten inside callbacks.
    values=(B,H,T)
    base=[xs for xs in product((B,H),repeat=3) if not all(xs)]
    unary=[v for v in product(values,repeat=3)
           if all(not all(map(apply,v,xs)) for xs in base)]
    test=list(product(unary,repeat=2))
    masks=[{c:sum(val(c,v[i],w[i])<<k for k,(v,w) in enumerate(test))
            for c in CS} for i in range(3)]
    checks=0
    for d,t,x in product(CS,repeat=3):
        if masks[0][d] & masks[1][t] & masks[2][x]:
            continue
        # Independent overestimate at the arbitrary arguments of y.
        for second_d, first_t, second_x in product(values,repeat=3):
            assert not (val(d,T,second_d) and val(t,first_t,B)
                        and val(x,B,second_x))
            if val(t,first_t,B) and val(t,T,H):
                assert not (val(d,T,second_d) and val(x,T,B))
            checks+=2
    # This extra condition on t holds for every triple of side values.
    for t in CS:
        for f,a,w in product(values,repeat=3):
            k=apply(f,apply(a,apply(w,H)))
            z=val(t,T,k)
            assert not val(t,z,B) or val(t,T,H)
    gates=[v for v in product(values,repeat=3)
           if (T,v[0],v[1]) in unary and (T,v[0],v[2]) in unary]
    assert not any(apply(u[0],apply(v[0],B)) and
                   apply(v[1],apply(u[1],H)) and apply(u[2],H)
                   for u,v in product(gates,repeat=2))
    # Test direct substitution on just two assignments, a=w=I.
    # Components are t with f=H, s with f=Z and l with f=Z.
    pool=set(gates+[(H,B,B)])
    while True:
        more={tuple(apply(a,b) for a,b in zip(v,w))
              for v,w in product(pool,repeat=2)}-pool
        if not more:
            break
        pool |= more
    for prefix,u,v in product(pool,repeat=3):
        if not all(apply(a,H) for a in prefix):
            continue
        if not (apply(u[0],H) and apply(u[2],H)):
            continue
        assert not (apply(u[0],apply(v[0],B)) and apply(v[1],H))
    print(checks,"callback implications,",len(gates)**2,"unary pairs,",
          len(pool)**3,"direct word triples")


if __name__ == '__main__':
    check_probes()
    typed()
    layouts()
    substitutions()
    no_shortcut()
