"""Finite checks of the two implications in the prefix table in offers.md."""
from collections import Counter
from itertools import product
from random import Random


def rank(sign,i,name):
    return sign,i,name


def schedule(n,wrong=False):
    """Make two activations per colour instance, each enabled by a prior record."""
    chronological=[]
    for i in range(n):
        chronological.extend([('enable','+',i),('event','+',i)])
    if not wrong:
        chronological.extend(('enable','-',i) for i in reversed(range(n)))
    for i in range(n):
        if wrong:
            chronological.append(('enable','-',i))
        chronological.append(('event','-',i))
    return {a:j for j,a in enumerate(chronological)}


def layout(lists,t):
    """Entries in display order. On the clipped reader omit the entire reverse list."""
    entries=[rank('left',0,'D')]
    if t=='outside':
        return entries+[rank('right',0,'D')]
    for i,record in enumerate(lists):
        entries.append(rank('+',i,'B'))
        entries.extend(rank('+',i,v) for v in record[t][0])
    entries.append(rank('centre',0,'B'))
    if t!='stop':
        entries.append(rank('centre',0,'H'))
        for i in reversed(range(len(lists))):
            entries.extend(rank('-',i,v) for v in lists[i][t][1])
            entries.append(rank('-',i,'H'))
        entries.append(rank('right',0,'D'))
    return entries


def sources(entries,i,v):
    for direction,j,x in entries:
        if direction in ('left','right'):
            yield 'D',(direction,j,x)
        if direction in ('+','-'):
            if j<i:
                yield direction,(direction,j,x)
            if j==i and x in ('B','H'):
                yield x,(direction,j,x)


def permitted(entries,i,side,kind,source):
    """The abstract bounds in the paper, specified as prefixes."""
    if kind=='D' or (kind,side) in [('B','+'),('H','-')]:
        return entries.index(source)+1
    if kind=='+' and side=='+':
        return entries.index(rank('+',i,'B'))
    if kind in ('+','B','other+'):
        return entries.index(rank('centre',0,'B'))
    assert kind in ('-','H','other-')
    return len(entries)-int(entries[-1][0]=='right')


def physical(lists,t,entry,when,tail):
    """Order using actual event times. At one line tail=1 follows visible scalars."""
    direction,j,x=entry
    if direction in ('left','centre','right'):
        return {'left':0,'centre':2,'right':4}[direction],0,int(x=='H'),tail
    plus,minus=lists[j][t]
    if direction=='+':
        return 1,when,(['B']+plus).index(x),tail
    return 3,-when,(minus+['H']).index(x),tail


def check_layout(lists,counts):
    n=len(lists)
    at=schedule(n)
    broken=schedule(n,True)
    for t in ('stop','pass1','pass2','outside'):
        entries=layout(lists,t)
        def mapped(clocks):
            def place(e):
                d,j,_=e
                return physical(lists,t,e,clocks.get(('event',d,j),0),0)
            return [place(e) for e in entries]
        visible=mapped(at)
        edited=mapped(broken)
        assert visible==sorted(set(visible))
        for i,rec in enumerate(lists):
            for v in 'abc':
                all_sides={side for readers in rec.values()
                           for side,ls in zip('+-',readers) if v in ls}
                own=next((d for d,j,x in entries if j==i and x==v),None)
                for side in all_sides:
                    if own==side:
                        continue
                    if own:
                        options=[('other'+own,rank(own,i,v))]
                    else:
                        options=sources(entries,i,v)
                    for kind,src in options:
                        cutoff=permitted(entries,i,side,kind,src)
                        # Original earlier positions map into the permitted prefix.
                        first=entries.index(src)+1
                        assert first<=cutoff,(t,i,side,kind,src,entries)
                        counts['forward']+=first
                        # Check reverse implications against the physical activation.
                        def bad(clocks):
                            event='enable' if kind in ('+','-') else 'event'
                            time=clocks[event,side,i]
                            return physical(lists,t,src,time,int(not own))
                        late=bad(at)
                        assert all(e<late for e in visible[:cutoff]),(t,i,v,kind,side,entries)
                        counts['reverse']+=cutoff
                        counts['records']+=1
                        counts['cross']+=int(bool(own))
                        if side=='+' and kind=='+':
                            broader=entries.index(rank('centre',0,'B'))
                            counts['unsafe+']+=int(any(e>=late for e in visible[:broader]))
                        if side=='-' and kind=='-':
                            counts['unsafe-']+=int(any(e>=bad(broken) for e in edited[:cutoff]))


def example(rng):
    record={}
    for t in ('stop','pass1','pass2'):
        sides=([],[])
        pool=list('abc')
        rng.shuffle(pool)
        for v in pool:
            choice=rng.choice(('omit','+') if t=='stop' else ('omit','+','-'))
            if choice!='omit':
                sides[int(choice=='-')].append(v)
        record[t]=sides
    return record


def take_minimum():
    """One track, two distinct primaries, up to three liabilities, one active point."""
    trials=safe=failures=0
    # Possible winners are 2 and 4. Each liability can be absent or follow its prefix.
    for active,a,b in product((2,4,9),repeat=3):
        primaries=[x for x in (active,a,b) if x!=9]
        if len(set(primaries))<len(primaries):
            continue
        for bounds in product((0,2,4),repeat=3):
            w=min(primaries,default=9)
            ok=all(w<=last for last in bounds)
            good=True
            for bads in product(*[[9]+[x for x in (1,3,5) if x>last] for last in bounds]):
                trials+=1
                good &= min((w,)+bads)==w
            assert ok==good
            safe+=int(ok)
            failures+=int(not ok)
    return trials,safe,failures


def main():
    counts=Counter()
    rng=Random(211222)
    for n in range(1,7):
        for _ in range(45):
            check_layout([example(rng) for _ in range(n)],counts)
    assert counts['unsafe+']>0 and counts['unsafe-']>0 and counts['cross']>0
    print('270 layouts',dict(sorted(counts.items())))
    print('minimum trials, safe rules and failures',*take_minimum())


if __name__=='__main__':
    main()
