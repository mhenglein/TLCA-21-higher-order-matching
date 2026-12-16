"""Small typed and combinatorial checks for insertion.md. Python 3.9+."""
from itertools import combinations, permutations, product

from joint import C, W
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, reduced, value, word


def operation(kind, b, p, w, c):
    if kind == 'D':
        return c(I,w)
    if kind == 'A':
        return c(lam([o], lambda _: c(I,K(w(b)))), K(b))
    if kind == 'L':
        return c(I,K(b))
    if kind == 'R':
        return c(K(b),I)
    if kind == 'Z':   # reset
        return w(b)
    if kind == 'H':   # a live source
        return c(K(p),I)
    if kind == 'E':   # re-enter c, with a fresh variable under a binder
        return c(lam([o], lambda x: c(K(b), K(x))), I)
    if kind == 'F':   # w in front
        return w(c(I, I))
    if kind == 'G':   # erase the first variable
        return c(I, I)
    assert False


def observe(n, body):
    # Return an endpoint Z, H or I (resume at z) and first readings.
    h, args = normal(lam([o,o,o]+[S]*n,body))[1]
    xs = []
    while args:
        assert 3 <= h < 3+n and len(args) == 1
        xs.append(h-3)
        h, args = args[0]
    assert 0 <= h < 3
    return reduced(xs), 'ZHI'[h]


def tables():
    return {kind: {rho: observe(1, lambda b,p,z,w: operation(
        kind,b,p,w,lam([S,S],lambda *v: word(rho,v,z)))) for rho in codes(2)}
        for kind in 'DALRZHEFG'}


def scan(table, stream, end):
    # A stream item is (role, name). v = index, x = surviving gap.
    rho = ()
    out, answer = table[rho]
    out = tuple(('w',i) for i in out)
    for role,i in stream:
        if answer != 'I':
            break
        if role == 'x':
            out += (('x',i),)
        elif i not in rho:
            assert role == 'v'
            rho += (i,)
            ws,answer = table[rho]
            out += tuple(('w',j) for j in ws)
    return reduced(out), (end if answer == 'I' else answer)


def from_term(kind, stream, end):
    n = 1+max((i for role,i in stream if role=='x'), default=-1)

    def body(b,p,z,w,*gaps):
        def callback(*v):
            t = b if end=='Z' else p
            for role,i in reversed(stream):
                t = (gaps if role=='x' else v)[i](t)
            return t
        return operation(kind,b,p,w,lam([S,S], callback))

    events,answer = observe(n+1,body)
    return tuple(('x',j-1) if j else ('w',0) for j in events), answer


def check_scan(tabs):
    # Enumerate short streams including repeated indices and a repeated gap.
    letters = (('v',0), ('v',1), ('x',0), ('x',1))
    total = resets = stops = 0
    for kind,tab in tabs.items():
        for length in range(5):
            for stream in product(letters, repeat=length):
                for end in 'ZH':
                    result = scan(tab,stream,end)
                    assert result == from_term(kind,stream,end)
                    total += 1
                    resets += tab[()][1] != 'I'
                    stops += result[1] != end
    assert tabs['A'][0,1] == ((0,),'Z')
    print(total, 'scans by open normalization,', resets, 'resets,',
          stops, 'changed endpoints')


def active_test(ts, tabs):
    # With one operation gap w the restriction is immediate.
    active = [tabs[t] for t in ts if tabs[t][()][1] == 'I']
    possible = [tab for tab in active if any(w for w,e in tab.values())]
    return len(possible) <= 1 or all(tab[()][0] for tab in possible)


def insert(state, kinds, choices, tabs, name):
    answer = []
    for (w,end),t in zip(state,kinds):
        stream = []
        for a in w:
            stream.append(('x',(a,0)))
            for j,i in enumerate(choices.get(a,())):
                stream.extend([('v',i), ('x',(a,j+1))])
        out,last = scan(tabs[t], stream, end)
        answer.append((tuple(name if role=='w' else i for role,i in out),last))
    return tuple(answer)


def worked(tabs):
    start = ((('a','b'),'Z'),(('a','c'),'Z'),(('a',),'H'),(('b','c'),'H'))
    assert active_test('LALR', tabs) and active_test('ALLR', tabs)
    assert active_test('AZLR', tabs) and not active_test('AALR', tabs)
    st = insert(start,'LALR',{'a':(0,), 'c':(1,)},tabs,'w2')
    st = insert(st,'ALLR',{('a',0):(0,), ('b',0):(1,)},tabs,'w1')
    keep = tuple((tuple(i for i in w if i=='w1' or i[0]=='w2'),e) for w,e in st)
    assert keep == ((('w1',),'Z'),((('w2',0),),'Z'),((),'H'),((),'H'))
    for (w,e),u in zip(keep, 'HHZZ'):
        assert (u if w else e) == 'H'
    es = arrow(S,S,S,o)
    x = lam([W,W,es,S], lambda y1,y2,e,w: y1(w,lam([S,S],lambda u,v:
            y2(w,lam([S,S],lambda a,c: e(lam([o],lambda z:u(a(z))),v,c))))))
    assert order(x.ty) == 5 and order(J.ty) == 4
    count = 0
    for edit in ('', 'first', 'second'):
        rows = []
        for i,(kind1,kind2) in enumerate(zip('DALLR','DLALR')):
            def row(b,g,p):
                def root(a,v,w):
                    return (g(lam([o],lambda z:a(v(w(z))))), a(v(b)), a(w(b)),
                            a(p), v(w(p)))[i]

                def y(kind):
                    return lam([S,C],lambda f,c: operation(kind,b,p,f,c))
                e = lam([S]*3,root)
                u = (I,K(p),K(p),K(b),K(b))[i]
                # Omit one useful operation by replacing it by c I I.
                return x(y('G' if edit=='first' else kind1),
                         y('G' if edit=='second' else kind2), e, u)
            test = read(row, i!=0)
            check_row(test, not (edit and i == {'first':1,'second':2}[edit]))
            rows.append(test)
            count += 1
        assert (normal(pack(rows)) == normal(J)) == (not edit)
    print('two-step reconstruction', keep, count, 'rows, three products')


def choose_first(state, choices):
    needed = set()
    for w,_ in state:
        seen = set()
        for i in w:
            for j,a in enumerate(choices[i]):
                if a not in seen:
                    needed.add((i,j))
                    seen.add(a)
    return {i:tuple(a for j,a in enumerate(v) if (i,j) in needed)
            for i,v in choices.items()}


def names(state):
    return set(i for w,_ in state for i in w)


def project(state, alphabet):
    return tuple((tuple(a for a in w if a in alphabet),e) for w,e in state)


def thin(result, choices, smaller):
    # From old output gaps recover a word for each merged gap.
    # Output of this function is the enlarged result, with names
    # of the original step. One w is left alone.
    table = {'w':('w',)}
    for a,full in choices.items():
        pos = 0
        current = ()
        for j in range(len(full)+1):
            current += ((a,j),)
            if j == len(full) or full[j] in smaller[a]:
                table[a,pos] = current
                pos += 1
                current = ()
        assert pos == len(smaller[a])+1
    return tuple((reduced(tuple(b for i in w for b in table[i])),e) for w,e in result)


def projected_steps(tabs):
    # Use every pair of reduced words over two names covering both names.
    # Check (i) deletion of inactive indices up to filling merged gaps,
    # (ii) pruning a predecessor, (iii) lifting the smaller choice.
    checks = merged = small = lifts = 0
    for a,b in product(codes(2),repeat=2):
        if set(a+b) != {0,1}:
            continue
        state = ((a,'Z'),(b,'H'))
        for opts in product(codes(2),repeat=2):
            choices = dict(enumerate(opts))
            sub = choose_first(state,choices)
            assert sum(map(len,sub.values())) <= len(state)*2
            for kinds in ('AL','FE','AZ','DF','HH'):
                actual = insert(state,kinds,choices,tabs,'w')
                got = insert(state,kinds,sub,tabs,'w')
                assert thin(got,choices,sub) == actual
                merged += sub != choices
                checks += 1
                letters = names(got)
                for target in [set()]+[{v} for v in letters]:
                    keep = {i for i,s in sub.items() if s}
                    keep.update(v[0] for v in target if v!='w')
                    assert len(keep) <= len(target)+2*len(state)
                    subout = insert(project(state,keep),kinds,sub,tabs,'w')
                    assert target <= names(subout)
                    assert project(subout,target) == project(got,target)
                    small += 1
                for keep in (set(),{0},{1}):
                    lifted = {v:sub[v] for v in keep}
                    s = insert(project(state,keep),kinds,lifted,tabs,'w')
                    t = insert(state,kinds,lifted,tabs,'w')
                    assert project(t,names(s)) == s
                    lifts += 1
    print(checks,'steps,',merged,'merges,',small,'predecessor cuts,',lifts,'lifts')


def both_needed():
    # One index, c H on both tracks. No two tracks share a name.
    # A zero-name target with both endpoints good needs rK=2.
    w = (((0,),'Z'),((1,),'Z'))
    tabs = {'A':{():((),'I'), (0,):((),'H')}}
    good = 0
    for n in range(3):
        for kept in combinations(range(2),n):
            ok = any(all(e=='H' for _,e in insert(
                project(w,kept),'AA',dict(zip(kept,vs)),tabs,'w'))
                     for vs in product(codes(1),repeat=n))
            assert ok == (n==2)
            good += ok
    assert good == 1


if __name__ == '__main__':
    probes = tables()
    worked(probes)
    check_scan(probes)
    projected_steps(probes)
    both_needed()
