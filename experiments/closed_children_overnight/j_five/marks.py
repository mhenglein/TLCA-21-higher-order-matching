"""Check the mark transfer of marks.md in bounded typed examples."""
from itertools import permutations, product
from random import Random

from blocks import probes
from insertion import observe, scan
from joint import C
from replay import I, J, K, S, arrow, lam, normal, o, order, pack
from rows import check_row, read
from source import codes, word


def two(kind,b,p,f,g,c):
    a = lam([o],lambda x:f(g(x)))
    z = lam([o],lambda x:g(f(x)))
    if kind=='a':
        return c(lam([o],lambda x:c(I,K(a(b)))), K(b))
    if kind=='d':
        return c(lam([o],lambda x:c(I,K(z(b)))), K(b))
    if kind=='m':
        return c(K(b),lam([o],lambda x:c(K(a(b)),I)))
    if kind=='c':
        return c(f,g)
    if kind=='q':
        return c(K(b),lam([o],lambda x:c(a,I)))
    if kind=='h':
        return c(K(b),lam([o],lambda x:c(K(z(p)),I)))
    if kind=='p':
        return f(g(p))
    if kind=='n':
        return f(c(I,g))
    raise ValueError(kind)


def tied(f,g,c):
    # All prefixes pass, but the new list on 3 after 12 differs
    # from the new list on 3 after 21.
    return c(I,I,lam([o],lambda x:c(K(f(g(x))),K(g(f(x))),I)))


def make():
    t = probes()
    for k in 'admcqhpn':
        t[k] = {w:observe(2,lambda b,p,z,f,g:two(
            k,b,p,f,g,lam([S,S],lambda *v:word(w,v,z)))) for w in codes(2)}
    t['*'] = {w:observe(2,lambda b,p,z,f,g:tied(
        f,g,lam([S]*3,lambda *v:word(w,v,z)))) for w in codes(3)}
    return t


def passing(tab,rho):
    out,end = scan(tab,[('v',j) for j in rho],'I')
    return tuple(a for role,a in out),end


def test(tab,k):
    families = {}
    for w in codes(k):
        out,e = passing(tab,w)
        family = frozenset(w)
        info = frozenset(out) if e=='I' else None
        if families.setdefault(family,info)!=info:
            return 1
    lists = {}
    for w in codes(k):
        out,e = passing(tab,w)
        if w and passing(tab,w[:-1])[1]=='I':
            key = frozenset(w[:-1]),w[-1]
            prev = set(passing(tab,w[:-1])[0])
            extra = tuple(a for a in out if a not in prev)
            if lists.setdefault(key,extra)!=extra:
                return 2
    return 0


def controls():
    assert all(not test(TABS[k],2) for k in DARK)
    assert all(test(TABS[k],2)==1 for k in 'qPQE')
    assert test(TABS['*'],3)==2
    assert passing(TABS['q'],(0,1))==((),'Z')
    assert passing(TABS['q'],(1,0))==((0,1),'I')
    assert passing(TABS['a'],(0,1))==((0,1),'Z')
    assert passing(TABS['d'],(0,1))==((1,0),'Z')
    assert passing(TABS['*'],(0,1,2))==((0,1),'I')
    assert passing(TABS['*'],(1,0,2))==((1,0),'I')
    print(len(DARK),'dark tables, two kinds of failed test')


def trace(kind,seq,end,placement):
    # Record each output name's unique parent on this track.
    tab = TABS[kind]
    pairs = [(('front',0),None)]
    used = set()
    rho = ()

    def event(parent):
        for w in tab[rho][0]:
            if w not in used:
                used.add(w)
                pairs.append((('w',w),parent))
        return tab[rho][1]

    last = event(None)
    stop = None
    stream = []
    for x in seq:
        stream.append(('x',(x,0)))
        for j,i in enumerate(placement[x]):
            stream.extend([('v',i),('x',(x,j+1))])
    for (role,a),j in zip(stream,range(len(stream))):
        if last!='I':
            break
        if role=='x':
            pairs.append(((role,a),a[0]))
        elif a not in rho:
            rho += (a,)
            stop = stream[j-1][1][0]
            last = event(stop)
    w,e = scan(tab,stream,end)
    assert tuple(a for a,x in pairs[1:])==w
    assert e==(end if last=='I' else last)
    return pairs,e,last,stop


def bins(w,marks):
    boxes = [[]]
    for a in w:
        if a in marks:
            boxes += [[a],[]]
        else:
            boxes[-1].append(a)
    return boxes


def shows(view,w,e,selected):
    outmarks, wanted, full = view
    if full and e!='H':
        return False
    if not full and not outmarks:
        return True
    actual = [a for a,x in w if a in selected]
    if not full:
        if wanted[-1] not in actual:
            return False
        actual = actual[:actual.index(wanted[-1])+1]
    return list(map(set,bins(actual,outmarks)))==list(map(set,bins(wanted,outmarks)))


def verify(rng,kind,seq,end,placements,live,counts):
    # Sample a matched part of the concrete output. Names beyond a
    # prefix may still be needed on other tracks, so keep their status.
    out,e,last,stop = trace(kind,seq,end,placements)
    full = e=='H' and rng.random()<0.75
    selected = {a for a,x in out if rng.random()<0.66}
    limit = len(out) if full or rng.random()<0.4 else rng.randrange(len(out)+1)
    wanted = [a for a,x in out[:limit] if a in selected]
    outmarks = {a for a in wanted if rng.random()<0.28}
    if not full and wanted:
        outmarks.add(wanted[-1])
    cuts = dict(out)
    marks = {cuts[a] for a in outmarks if cuts[a] is not None}
    view = outmarks,wanted,full
    keep = {x for a,x in out if a in wanted and a[0]=='x'}
    keep.update(x for x in seq if placements[x])

    if full and last=='I':
        need,h = seq,'H'
    else:
        h = 'Z'
        cut = stop if full else cuts[wanted[-1]] if wanted else None
        need = seq[:seq.index(cut)+1] if cut is not None else ()
    kept = [x for x in need if x in keep]
    if live:
        marks.update(x for x in kept if placements[x])
    if h=='Z' and kept:
        assert kept[-1] in marks
    assert len(marks)<=len(outmarks)+(len(seq) if live else 0)

    # Exhaust the representative orders for this generated request.
    for chunks in product(*(permutations(l) for l in bins(kept,marks))):
        alt = tuple(x for chunk in chunks for x in chunk)
        w,j,_,_ = trace(kind,alt,h,placements)
        assert shows(view,w,j,selected),(kind,seq,kept,alt,placements,view,w)
        counts[0] += 1
        counts[1] += (alt!=tuple(kept))
    counts[2] += (len(outmarks)>len(marks))
    counts[3] += (full and last=='H')
    counts[4] += bool(not full and wanted and wanted[-1][0]=='w'
                      and last=='Z' and cuts[wanted[-1]]==stop and stop is not None)


def examples():
    rng = Random(30012)
    counts = [0]*5
    for _ in range(3600):
        live = rng.randrange(4)==0
        kind = rng.choice(DARK+'qhpnPQE' if live else DARK)
        seq = tuple(rng.sample(range(6),rng.randrange(7)))
        placements = {x:rng.choice(codes(2)) for x in seq}
        verify(rng,kind,seq,rng.choice('HZ'),placements,live,counts)
    assert all(counts)
    print(counts[0],'representatives,',counts[1],'reordered,',counts[2],
          'fewer marks,',counts[3],'live stops at p,',counts[4],'ends at a stop name')


def typed():
    # Opposite lists on a shared event, a stop with reversed events,
    # and one exceptional input. Neither outside gate works on L,R.
    ytype = arrow(S,S,C,o)
    count = 0
    for mode in ('all','omit','gate'):
        def term(y,f,g,e):
            if mode=='all':
                return y(f,g,e)
            return e(I,I) if mode=='omit' else f(e(I,I))
        x = lam([ytype,S,S,C],term)
        assert order(x.ty)==5 and order(J.ty)==4
        rows = []
        for kind in 'DamqdLR':
            def body(b,g,p):
                def head(f,w,c):
                    if kind=='D':
                        return c(I,lam([o],lambda x:f(w(x))))
                    if kind=='L':
                        return c(I,K(b))
                    if kind=='R':
                        return c(K(b),I)
                    return two(kind,b,p,f,w,c)

                def e(u,v):
                    if kind=='D':
                        return g(lam([o],lambda z:u(v(z))))
                    if kind=='L':
                        return u(p)
                    if kind=='R':
                        return v(p)
                    if kind in 'mq':
                        return v(u(p if kind=='q' else b))
                    return u(v(b))
                w = I if kind in 'Dq' else K(b if kind in 'LR' else p)
                return x(lam([S,S,C],head),w,w,lam([S,S],e))
            row = read(body,kind!='D')
            ok = not (mode=='omit' and kind in 'adm' or mode=='gate' and kind in 'LR')
            check_row(row,ok)
            rows.append(row)
            count += 1
        assert (normal(pack(rows))==normal(J))==(mode=='all')
    print(count,'typed rows and three packed J products')


if __name__=='__main__':
    TABS = make()
    DARK = 'admcAVULRZFnG'
    controls()
    examples()
    typed()
