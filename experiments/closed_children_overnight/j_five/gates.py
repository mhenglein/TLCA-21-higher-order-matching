"""Explicit small calculations for gates.md, Python 3.9+."""
from itertools import product
from random import Random

from blocks import probes, y
from insertion import operation, scan
from joint import C, CS, W, B, T, H, val
from replay import I, J, K, S, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, reduced


def form(kind, events, index, gate):
    # All examples emit at most one name, w.
    table = TABS[kind]
    word = []
    seq = ()
    first = cut = None
    for h,a in enumerate(events):
        word.extend([('place',h),('left',a)])
        if index[a] not in seq:
            seq += (index[a],)
            w,e = table[seq]
            if w and first is None:
                assert gate != 'Z'
                first = a
                if gate=='H':
                    cut = a
                    break
                word.append('w')
            if e=='Z':
                cut = a
                break
        word.append(('right',a))
    else:
        word.append(('place',len(events)))
    endpoint = 'old' if cut is None else 'Z'
    return word,endpoint,cut,cut if first==cut and gate=='I' else None


def projection(kind, events, index, cut, copies, need_copy):
    # Cut the old lines first, then run on just the visible events.
    # Identify the pre-event copies with the new w, using first readings.
    stream = []
    for h,a in enumerate(events):
        stream.extend([('x',('place',h)),('x',('left',a))])
        if a in copies and (a!=cut or need_copy is not None):
            stream.append(('x','w'))
        if a==cut:
            break
        stream.extend([('v',index[a]),('x',('right',a))])
    else:
        stream.append(('x',('place',len(events))))
    output, end = scan(TABS[kind],stream,'old')
    assert end=='old', 'a visible event stopped'
    return list(reduced('w' if tag=='w' else v for tag,v in output)), (
        'old' if cut is None else 'Z')


def templates():
    seen = late = mark = 0
    for n in range(1,4):
        # Give each selected copy an index, presence and reading order.
        for paths in product(codes(n),repeat=2):
            if set().union(*paths) != set(range(n)):
                continue
            for index in product((0,1),repeat=n):
                for alpha in ('APUL','APQULR'):
                    for names in product(alpha,repeat=2):
                        def gate(k):
                            if alpha=='APUL':
                                return 'I'
                            return 'H' if k=='A' else 'Z' if k in 'LR' else 'I'
                        rows = [form(k,seq,index,gate(k))
                                for k,seq in zip(names,paths)]
                        copies = {x for _,_,_,x in rows if x is not None}
                        for (w,end,cut,x),k,seq in zip(rows,names,paths):
                            assert projection(k,seq,index,cut,copies,x)==(w,end)
                            mark += int(cut is not None and gate(k)=='H' and
                                        form(k,seq,index,'I')[3] is not None)
                        late += int(bool(copies))
                        seen += 1
    assert late and mark
    print(seen,'layouts,',late,'with a pre-index copy,',mark,'gate cuts at A emissions')


def boundary():
    t,s = ((0,1),(1,0))
    index = (0,1)
    a,b = form('A',t,index,'I'), form('Q',s,index,'I')
    assert a[3]==1 and b[1]=='old'
    assert projection('A',t,index,a[2],{1},1)==a[:2]
    assert projection('Q',s,index,None,{1},None)!=b[:2]
    assert not any(TABS['A'][rho][0] and TABS['A'][rho][1]=='I' for rho in codes(2))
    # Logical relation of section 7 on all related unary and callback triples.
    related = [x for x in product((B,T,H),repeat=3) if B in x or x==(T,T,T)]
    pairs = list(product(related,repeat=2))
    masks = [{c:sum(val(c,u[h],v[h])<<i for i,(u,v) in enumerate(pairs))
              for c in CS} for h in range(3)]
    count = 0
    for d,t,s in product(CS,repeat=3):
        if masks[0][d] & masks[1][t] & masks[2][s]:
            continue
        for f,g,h in related:
            assert not (val(d,f,T) and val(t,val(t,T,int(g==H)),B)
                        and val(s,B,val(s,h,T)))
            count += 1
    assert (T,H,B) in related
    assert all(not (d==T and H in (t,s) and B not in (t,s))
               for d,t,s in related)
    print(count, 'related argument pairs at the obstruction')


def last():
    # Before composing the next step, only the prefix and endpoint
    # survive. Test several first readings per event and shielding.
    rnd = Random(421)
    stop = protection = diff = dropped = 0
    for _ in range(180):
        steps = []
        for j in range(10):
            # New gates at fresh names x,y. z can occur behind h.
            names = [('x',j), ('y',j)]
            actions = [rnd.choice(('I','H','Z')) for _ in range(2)]
            displays = []
            for _ in range(3):
                events = rnd.choice(codes(2))
                first = next((i for i in events if actions[i]!='I'),None)
                g = (actions[first] if first is not None else 'I')
                if g=='Z':
                    # Discard this proposal on this track.
                    events = ()
                    g = 'I'
                if g=='H' and any(actions[i]=='Z' for i in events):
                    protection += 1
                before = events if g=='I' else events[:events.index(first)]
                raw = rnd.choice(('I','I','I','Z'))
                displays.append((rnd.randrange(6), tuple(names[i] for i in before),
                                 'H' if g=='H' else raw))
            steps.append(displays)
        marks = {max(j for j,s in enumerate(steps) if s[t][2]=='H')
                 for t in range(3) if any(s[t][2]=='H' for s in steps)}
        assert len(marks)<=3

        def run(change):
            nonlocal dropped,stop
            rows = [((),e) for e in 'HZH']
            log = []
            for j,step in enumerate(steps):
                for t,(offset,piece,finish) in enumerate(step):
                    w,e = rows[t]
                    if change and j not in marks and finish=='H':
                        finish = 'Z'
                        dropped += 1
                    stop += finish=='Z'
                    w = w[:offset]+piece+(w[offset:] if finish=='I' else ())
                    rows[t] = w, e if finish=='I' else finish
                log.append(tuple(rows))
            return log

        a,b = run(False), run(True)
        assert a[-1]==b[-1]
        for x,y_ in zip(a,b):
            assert [v for v,_ in x]==[v for v,_ in y_]
            diff += int(x!=y_)
    assert dropped and protection and diff and stop
    print(dropped,'earlier hits changed,',protection,'later misses shielded,',
          diff,'intermediate endpoint changes')


def typed():
    count = 0
    for mode in ('ok','erase','front','limit'):
        def make(y0,e,w):
            if mode=='ok':
                return y0(w,e)
            return w(e(I,I)) if mode=='front' else e(I,I)
        x = lam([W,C,S],make)
        assert order(x.ty)==5 and order(J.ty)==4
        rows = []
        for k in 'VAQ' if mode=='limit' else 'DAPQLR':
            def body(b,g,p):
                yy = (y(k,b) if k in 'VDPQ' else
                      lam([S,C],lambda f,c:operation(k,b,p,f,c)))
                def source(u,v):
                    if k in 'DV':
                        return g(lam([o],lambda z:u(v(z))))
                    if k=='L':
                        return u(p)
                    if k=='R':
                        return v(p)
                    if k=='Q':
                        return v(u(p))
                    return u(v(b if k=='A' and mode!='limit' else p))
                w = K(p) if k=='A' else K(b) if k in 'LR' or (
                    k=='Q' and mode=='limit') else I
                return x(yy,lam([S,S],source),w)
            row = read(body,k not in 'DV')
            check_row(row,not (mode=='erase' and k=='A' or mode=='front' and k in 'LR'))
            rows.append(row)
            count += 1
        assert (normal(pack(rows))==normal(J)) == (mode in ('ok','limit'))
    print(count,'typed rows, four packed products')


if __name__=='__main__':
    TABS = probes()
    templates()
    boundary()
    last()
    typed()
