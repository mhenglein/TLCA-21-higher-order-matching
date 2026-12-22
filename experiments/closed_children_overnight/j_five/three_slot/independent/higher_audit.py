"""Independent counts for higher.md. Imports our bounded combinatorial test only.
No normalization and no large explicit word. Python 3.9 or later, without -O."""
from fractions import Fraction as Q
from decimal import Decimal,localcontext
from collections import Counter
from audit import eligible,quadword,tripleword,fixedword,complete,physical

def small(p,z):
    # List of groups by (number of individual letters, required positions).
    groups=[]
    while z>=4:
        groups.append((4,36))
        z-=4
    if z:
        groups.append((6-z,(0,65,29,13)[z]))
        p-=3-z
    assert p>=0
    while p>=3:
        groups.append((6,145))
        p-=3
    return groups+[(2,3)]*p

def direct(p,z):
    groups=small(p,z)
    n=2*p+z
    assert sum(v for v,f in groups)==n
    return sum(f<<(n-v) for v,f in groups)

def no_bit_histories(D):
    pending=['']
    win=[]
    size=0
    for d in range(1,D+1):
        size+=len(pending)
        following=[]
        for h in pending:
            for c in 'LR':
                if eligible(h+c): win.append(h+c)
                else: following.append(h+c)
        pending=following
    return size,win,pending

def failures(h,t,q):
    # Classify by LAST L in added turns. All suffixes with no L give one case.
    # A final L on the entire history is always affordable because of its length.
    d=len(h)
    assert d+t-2>=q+6 and 'L' in h
    bad=int(h.rfind('L')<q+6)
    for offset in range(t-1):
        if d+offset<q+6: bad+=1<<offset
    assert bad==(0 if d>q+6 else 1<<(q+6-d))
    return bad

def frame(s):
    D=s//2
    q=(s-1).bit_length()
    nodes,stops,rest=no_bit_histories(D)
    assert rest==['L'+'R'*(D-1),'R'*D] and nodes==2*D
    freq=Counter(map(len,stops))
    assert all(freq[d]=={2:1,3:4}.get(d,2) for d in range(2,D+1))
    value=nodes+sum((1<<(2*s-len(r)))-1 for r in rest)
    ideals=Counter()
    for h in stops:
        d=len(h)
        n=2*s-d
        pa=3*(n//12)
        pb=s-d-pa
        a,b=2*pa,2*pb+d
        assert min(pa,pb)*8>=s and 0<=b-a<=11 and d+a>=s-4
        assert max(len(small(pa,0)),len(small(pb,d)))<=1<<q
        assert (direct(pa,0)<<b)+(direct(pb,d)<<a)==direct(s-d,d)
        ideals[d]+=direct(s-d,d)
        for t,p,z in [(b,pa,0),(a,pb,d)]:
            v=2*p+z
            bad=failures(h,t,q)
            value+=((1<<t)-bad)*direct(p,z)+bad*((1<<v)-1)
    return value,ideals

def loss_ticks(d):
    t=d%4
    return 16*d+(d+(3-t)%3+2)//3-16*(d//4)-(0,2,4,8)[t]

def tail():
    # A different geometric sum. For d>=4 condition on d-4 = 12k+j.
    # The law of k is geometric with ratio 1/4096. Its mean is 1/4095.
    base=Q(loss_ticks(2),4)+Q(loss_ticks(3),2)
    offset=sum(Q(loss_ticks(4+j),1<<j) for j in range(12))
    mass=sum(Q(1,1<<j) for j in range(12))
    extra=Q(1,4)*(offset/mass+Q(148,4095))
    return (base+extra)/64

def rounds():
    word=quadword('abcd',True)
    cert='1230 1230 21320 1320 12310 2310 2130 123012'.split()
    assert ''.join(cert)==''.join(str(ord(x)-65) for x in word)
    assert all(set(w)==set('0123') for w in cert)
    # A sample of all group interleavings. Use exact first and last indices,
    # check every cross-copy gap, and independent projection of the output.
    for groups in [('ABabCc','def'),('ABCabc','defg'),('abc','DEdeF','g'),('abC','dEFe','Gg')]:
        u=sum(map(len,groups))
        parts={}
        for g in groups:
            assert len(physical(g)) in (1,3,4)
            w={1:fixedword,3:tripleword,4:lambda s:quadword(s,True)}[len(physical(g))](g)
            k=1<<(len(g)-1)
            assert complete(w)>=k
            cuts=[0]
            for _ in range(k-1):
                cuts.append(1+max(w.index(a,cuts[-1]) for a in physical(g)))
            cuts.append(len(w))
            rs=[w[i:j] for i,j in zip(cuts,cuts[1:])]
            assert all(set(v)==set(physical(g)) for v in rs)
            parts[g]=rs*(1<<(u-len(g)))
        union=''.join(''.join(row) for row in zip(*parts.values()))
        assert complete(union)>=1<<(u-1)
        for g in groups:
            others=''.join(a for a in groups if a!=g)
            sep=fixedword(others)
            inds=[i for i,c in enumerate(union) if c in physical(g)]
            block=len(inds)//(len(sep)+1)
            for k,c in enumerate(sep,1):
                lo=inds[k*block-1]+1
                hi=inds[k*block]
                assert c in union[lo:hi] and set(physical(others))<=set(union[lo:hi])
    print('Rounds and finite interleavings passed')

if __name__=='__main__':
    rounds()
    s=288
    a,ideals=frame(s)
    full=4**s
    print('N_s',a)
    with localcontext() as ctx:
        ctx.prec=55
        print('Ratio',Decimal(a)/Decimal(full))
    print('Ticks',*[loss_ticks(j) for j in range(2,16)])
    print('Expected loss',tail())
    assert tail()==Q(8951,13104)
    for d in range(2,s//2+1):
        assert loss_ticks(d+12)-loss_ticks(d)==148
        assert Q(145*s,192)-Q(direct(s-d,d),1<<(2*s-d))==Q(loss_ticks(d),64)
    target=Q(2168169,10000)
    err=Q(145*s,192)*Q(1,1<<269)
    assert Q(a,full)>Q(145*s,192)-tail()-err-Q(145*s,192)*Q(2,1<<144)>target
    for k in (16,23,24):
        part=Q(sum(ideals[d] for d in range(2,k+1)),full)
        print(k,part,'minus target',part-target,float(part-target))
        assert (part-err>target)==(k>=24)
