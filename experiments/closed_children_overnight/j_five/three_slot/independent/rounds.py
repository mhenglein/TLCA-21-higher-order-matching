"""An alternative realization of the six-name program by whole rounds.
Imports only our own symbolic program constructor and recognizer (audit.py).
All checks on the word are independent of any proposed embedding.
"""
import audit as a
from collections import Counter
import hashlib
assert __debug__
exceptions=[]
def interleave(A,B,aa,bb):
    ratio=len(bb)//len(aa)
    assert len(aa)==2**len(B) and len(bb)==2**len(A)
    out=[]
    for i,w in enumerate(aa):
        # If every round is complete, a required separator can be placed freely.
        # At the two-singleton exception the last chunk needs only one separator.
        assert set(w)==set(A.upper())
        count=a.complete(w)
        if count<ratio:
            exceptions.append((a.shape(A),a.shape(B),i,w))
            assert (a.shape(A),a.shape(B),i,ratio)==((0,2),(0,1),1,2)
            out.extend((bb[2*i],w,bb[2*i+1]))
            continue
        off=0
        for t in range(ratio):
            end=len(w) if t+1==ratio else max(w.index(c,off) for c in set(w))+1
            r=w[off:end]
            assert set(r)==set(w)
            out.extend((bb[ratio*i+t],r))
            off=end
    return ''.join(out)

def check():
    a.weave=interleave
    original=a.build
    costs=Counter()
    def proof(s,h='',spent=frozenset()):
        node,w,c=original(s,h,spent)
        assert len(w)==c and set(w)==set(s.upper())
        assert a.end(node,w)==c
        p,z=a.shape(s)
        e=len(a.eligible(h)-spent)
        if s: assert a.complete(w)>=2**p
        if (p,z)==(0,4) and e>=2: assert a.complete(w)>=8
        if (p,z)==(0,3) and e>=2: assert a.complete(w)>=4
        if s and len(h)>1 and a.eligible(h) and not a.eligible(h[:-1]):
            costs[len(h),c]+=1
        return node,w,c
    a.build=proof
    P,w,c=proof('ABCDEFabcdef')
    assert c==15548
    a.audit(P)
    print('By length of first eligible history, cost and multiplicity',sorted(costs.items()))
    print('Two-singleton exceptions',exceptions)
    print('Statistics',a.counts)
    print('Entire-round word',len(w),hashlib.sha256(w.encode()).hexdigest())
    assert a.end(P,w)==15548
if __name__=='__main__': check()
