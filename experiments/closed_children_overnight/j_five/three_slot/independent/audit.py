"""Independent bounded test of the interval-word claims. No manuscript imports.
Use Python >=3.9 without -O. Does not reduce lambda terms or prove the lower bound.
Y and X are uppercase and lowercase of one physical name, respectively.
The program just contains letters and bit indices, no assigned word positions.
A separate minimum-end recognizer finds simultaneous assignments from scratch.
"""
from collections import Counter, defaultdict
from itertools import product, permutations
from hashlib import sha256
from fractions import Fraction as Q
import sys
assert __debug__
print(sys.version)
def histories(n):
    return map(''.join,product('LR',repeat=n))

def eligible(h):
    # A test has an L strictly after it, and if skipped has a later skip.
    return {i for i,d in enumerate(h) if 'L' in h[i+1:] and (d=='L' or 'R' in h[i+1:])}

def check_E():
    edges=0
    for i in range(13):
        for h in histories(i):
            j=h.rfind('L')
            k=h.rfind('R')
            a=eligible(h)
            assert a==set(range(j))-{k}
            assert len(a)==max(0,j-int(0<=k<j))
            for c in 'LR':
                new=eligible(h+c)
                assert a<=new
                edges+=1
                if c=='L' and j>=0:
                    assert len(new)-len(a)==max(1,len(h)-j-1)
    print('Eligibility extensions',edges,'single trailing R example',[(h,sorted(eligible(h))) for h in ['LLLLLLR','LLLLLLRL']])

def physical(s): return ''.join(sorted(set(s.upper())))
def shape(s):
    k=len(physical(s))
    return len(s)-k, 2*k-len(s)
def split(s):
    a=physical(s)
    return [''.join(x for x in a if s.upper().count(x)==k) for k in (2,1)]
def lastword(s):
    p,z=split(s)
    n=len(s)
    return (z+p+z+p+p)*(1<<(n-2)) if p else z*(1<<(n-1))
def fixedword(s):
    # Inorder position k>=1 names the letter with index n-1-v_2(k).
    return ''.join(s[-(k&-k).bit_length()].upper() for k in range(1,1<<len(s)))
def arrange(s,x):
    return ''.join(c for a in physical(s).replace(x,'')+x for c in s if c.upper()==a)
def lengthF(s):
    return sum((1<<len(s))-(1<<(len(s)-s.upper().count(x))) for x in physical(s))
def tripleword(s):
    w=lastword(s)
    m=len(w)//2
    assert w[:m]==w[m:] and w[m-1]!=w[m]
    x,=set(w)-{w[m-1],w[m]}
    return w[:m]+x+w[m:]
L13='1230123021320132'
L12='123012301230123'
def quadword(s,full):
    digits=L13+'0123'+''.join(str(3-int(c)) for c in reversed(L13 if full else L12))
    return ''.join(physical(s)[int(c)] for c in digits)
def is_subsequence(a,w):
    r=iter(w)
    return all(x in r for x in a)
def complete(w):
    alpha=set(w)
    n=0
    pending=alpha.copy()
    for c in w:
        pending.discard(c)
        if not pending:
            n+=1
            pending=alpha.copy()
    return n

def check_certs():
    for idx,ps in enumerate(((7,6,5),(5,6,7),(5,6,7),(5,7,6))):
        x=str(idx)
        tr=(L13+'0123'[:idx]).replace(x,'')
        short=(L12+'0123'[:idx]).replace(x,'')
        assert tr==['1231232132132','2302302320320','1301301301301','120120212012012'][idx]
        assert short.startswith(('123','230','130','120')[idx]*4)
        for t,k in zip(sorted(set(tr)),ps):
            assert tr[k]==t
            a,b=sorted(set(tr)-{t})
            for side in [tr[:k],tr[k+1:]]:
                assert all(is_subsequence(x,side) for x in (a+b+a,b+a+b))
        assert all(is_subsequence(fixedword(''.join(order)), short) for order in permutations(set(short)))
    print('Four singleton certificates passed')
    variants=0
    for m in range(1,7):
        a='ABCDEF'[:m]
        for flags in product((False,True),repeat=m):
            s=a+''.join(x.lower() for x,twice in zip(a,flags) if twice)
            w=lastword(s)
            assert len(w)==lengthF(s)
            for x in a:
                goal=fixedword(arrange(s,x))
                assert is_subsequence(goal,w)
                assert w.count(x)==goal.count(x)
                variants+=1
                if m==3:
                    wt=tripleword(s)
                    assert len(wt)==1+len(w)
                    assert complete(wt)>=1<<(len(s)-1)
                    mid=len(w)//2
                    k=wt.index(x,mid-1,mid+2)
                    t=s.replace(x,'',1)
                    for y in a.replace(x,''):
                        goal=fixedword(arrange(t,y))
                        assert is_subsequence(goal,wt[:k]) and is_subsequence(goal,wt[k+1:])
    print('Terminal choices passed',variants)

# A program is None, (letter,left,right) or (index,left,right).
# Repetition of the same Python object in disjoint subtrees is just an abbreviation.
def fixed(s):
    t=None
    for x in reversed(s):
        t=(x,t,t)
    return t
def select(ids,options):
    assert (len(options)-1).bit_length()==len(ids)
    terms=[options[i%len(options)] for i in range(1<<len(ids))]
    for k in reversed(ids):
        terms=[(k,l,r) for l,r in zip(terms[::2],terms[1::2])]
    return terms[0]
def query(h,spent,n):
    b=sorted(eligible(h)-spent)[:n]
    assert len(b)==n,(h,spent,n)
    return b,spent.union(b)
def last(s,h,spent,omit=''):
    opts=[fixed(arrange(s,x)) for x in physical(s) if x!=omit]
    ids,_=query(h,spent,(len(opts)-1).bit_length())
    return select(ids,opts)
def triple(s,h,spent,inner=False):
    ids,taken=query(h,spent,2)
    order=physical(s)
    if not inner:
        wt=tripleword(s)
        k=len(wt)//2
        order=wt[k-1:k+2]
    opts=[]
    for x in order:
        v=next(v for v in s if v.upper()==x)
        t=s.replace(v,'')
        opts.append((v,*(last(t,h+d,taken,x) for d in 'LR')))
    return select(ids,opts)
def quad(s,h,spent,full):
    ids,taken=query(h,spent,2)
    opts=[]
    for v in sorted(s):
        t=s.replace(v,'')
        left=triple(t,h+'L',taken,True)
        right=triple(t,h+'R',taken,True) if full else last(t,h+'R',taken)
        opts.append((v,left,right))
    return select(ids,opts)

# Attach a word-position-free residual program to each history.
def prefix(s,trees):
    nodes=trees
    for v in reversed(s):
        nodes=[(v,l,r) for l,r in zip(nodes[::2],nodes[1::2])]
    root,=nodes
    return root

# Proof of fit: this recognizer computes the least end of any admitting prefix
# starting at offset i. There is no state shared by the children of a bit except
# their input word. At a first, the least left endpoint permits the earliest
# possible pivot, so leaves the largest available suffix.
def end(node,w,i=0):
    if node is None: return i
    x,l,r=node
    j=end(l,w,i)
    if type(x)==int:
        return max(j,end(r,w,i))
    k=w.index(x.upper(),j)
    return end(r,w,k+1)

def check_negative():
    w='ABC'*4
    assert all(is_subsequence(fixedword(''.join(p)),w) for p in permutations('ABC'))
    p=triple('ABC','LLLL',set())
    try: end(p,w)
    except ValueError: pass
    else: raise AssertionError('single-order check should not suffice')
    assert end(p,tripleword('ABC'))==13
    print('All fixed orders fit','ABC'*4,'shared pivots rejected as expected')

# Use rightmost matches, without carrying forward any position metadata.
# Put B_{Ri} before the whole A_i, to separate it from A_{i-1}.
# Then put the other B words immediately after the separator they need.
rounds=defaultdict(list)
short4=[]
totals={}
def weave(a,b,aa,bb):
    r=1<<(len(a)-len(b))
    separators=fixedword(a)
    out=[]
    for i,u in enumerate(aa):
        rounds[shape(a),shape(b),r].append(complete(u))
        chunk=separators[r*i:r*(i+1)]
        js=[]
        k=len(u)
        for x in chunk[::-1]:
            k=u.rindex(x,0,k)
            js.append(k)
        js=js[::-1]
        cuts=[0]+[k+1 for k in js[:r-1]]+[len(u)]
        assert len(cuts)==r+1
        for t,(left,right) in enumerate(zip(cuts,cuts[1:])):
            out.extend((bb[r*i+t],u[left:right]))
    return ''.join(out)

def build(s,h='',spent=frozenset()):
    assert len(h)+len(s)==12 and spent<=eligible(h)
    if not s: return None,'',0
    pairs,singles=split(s)
    p,z=shape(s)
    e=len(eligible(h)-spent)
    if e==0:
        v=pairs[0] if pairs else s[0]
        (left,u,i),(right,vv,j)=[build(s.replace(v,''),h+d,spent) for d in 'LR']
        return (v,left,right),u+v.upper()+vv,1+i+j
    table={(4,2):(3,0),(3,3):(3,0),(2,4):(2,0),(1,5):(0,4),(0,5):(0,4),(0,6):(0,3)}
    if e==1: table.update({(0,3):(0,2),(1,2):(1,0),(3,0):(2,0)})
    if e==3: table[0,4]=(0,3)
    if (p,z) in table:
        i,j=table[p,z]
        names=pairs[:i]+singles[:j]
        a=''.join(v for v in s if v.upper() in names)
        b=''.join(v for v in s if v.upper() not in names)
        assert len(a)>=len(b)>0 and not set(physical(a))&set(physical(b))
        ids,taken=query(h,spent,1)
        aa,wa,ca=zip(*(build(a,h+t,taken) for t in histories(len(b))))
        bb,wb,cb=zip(*(build(b,h+t,taken) for t in histories(len(a))))
        if h=='LL':
            print('LL components',Counter(ca),sum(ca),Counter(cb),sum(cb))
        wp=weave(a,b,wa,wb)
        program=select(ids,[prefix(a,bb),prefix(b,aa)])
        cost=sum(ca)+sum(cb)
        assert len(wp)==cost and end(program,wp)==cost
        return program,wp,cost
    if (p,z)==(0,4) and e>=4:
        if e==4: short4.append((h,sorted(spent),len(eligible(h+'L'))-len(eligible(h))))
        return quad(s,h,spent,e>=5),quadword(s,e>=5),35+int(e>=5)
    if p+z==3 and e>=3:
        return triple(s,h,spent),tripleword(s),lengthF(s)+1
    return last(s,h,spent),lastword(s),lengthF(s)

# Cross-check every bit and path, without consulting positions used to build the word.
counts=Counter()
def audit(node,h='',spent=None,first=''):
    if spent is None: spent={}
    if node is None:
        counts['leaves']+=1
        assert sorted(first)==sorted('ABCDEFabcdef')
        s=h.rfind('L')
        if s<0:
            assert first=='ABCDEFabcdef' and not spent
            return
        assert all(k<s for k in spent)
        p=h.rfind('R',0,s)
        if p in spent:
            assert spent[p]>s+1
            counts['order-stop-at-bit']+=1
        counts['raw-core']+=2+len(h)-s-1+int(p>=0)
        return
    x,l,r=node
    if type(x)==int:
        counts['bits']+=1
        assert 'L' in h and x in eligible(h) and x not in spent
        for t in (l,r): audit(t,h,dict(list(spent.items())+[(x,len(h))]),first)
    else:
        counts['first']+=1
        counts['raw-core']+=1
        assert x not in first
        for d,t in zip('LR',(l,r)): audit(t,h+d,spent,first+x)

def verify_six():
    s='ABCDEFabcdef'
    P,w,c=build(s)
    assert c==len(w)==15548 and end(P,w)==len(w)
    print('Rightmost-weave word length',c,'sha256',sha256(w.encode()).hexdigest())
    print('Four-singleton e=4 instances',short4)
    for k,r in sorted(rounds.items()): print(k,len(r),min(r))
    print('Counts by first two turns')
    offset=0
    for d,t in zip(histories(2),[P[1][1],P[1][2],P[2][1],P[2][2]]):
        j=end(t,w,offset)
        totals[d]=j-offset
        print(d,totals[d])
        if d!='RR': assert w[j]==('A' if d=='LR' else 'B')
        offset=j+1
    assert sum(totals.values())+3==len(w)
    audit(P)
    print(counts,'raw with 23 tail rows',counts['raw-core']+23)
    assert [counts[k] for k in ('first','bits','leaves','raw-core')]==[65193,8630,73824,358907]
    for k in [0,len(w)//2,len(w)-1]:
        try: end(P,w[:k]+w[k+1:])
        except ValueError: pass
        else: raise AssertionError(('word unexpectedly shortened',k))

if __name__=='__main__':
    check_E()
    check_certs()
    check_negative()
    verify_six()
