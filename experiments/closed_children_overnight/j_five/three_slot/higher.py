"""Exact integer for the general construction. No enumeration of arbitrary answers.
Use Python 3.12. All arithmetic except the displayed decimal is exact.
"""
from fractions import Fraction as Q
from decimal import Decimal, localcontext

def histcount(d):
    return 1 if d==2 else 4 if d==3 else 2

def prob(d):
    return Q(histcount(d),2**d)

def excess(p,z):
    t=z%4
    r=(3-t)%3
    return Q((p-r)//3,64)+Q(z//4,4)+[0,Q(1,32),Q(1,16),Q(1,8)][t]

def value(p,z):
    return Q(3*p+2*z,4)+excess(p,z)

def loss(d):
    return Q(145*288,192)-value(288-d,d)

def cost(s):
    assert s>=288 and s%6==0
    q=(s-1).bit_length()
    D=s//2
    # Number of first tests before any of the stopping histories is reached.
    size=2*D
    assert sum(histcount(d) for d in range(2,D+1))+2-1==size
    size+=2*(2**(2*s-D)-1)
    for d in range(2,D+1):
        p=s-d
        n=2*s-d
        pa=3*(n//12)
        pb=p-pa
        a=2*pa
        b=n-a
        assert min(pa,pb)>=s//8 and 0<=b-a<=11 and d+a>=s-4
        va=value(pa,0)
        vb=value(pb,d)
        assert va+vb==value(p,d)
        assert va+vb==Q(145*s,192)-loss(d)
        # Bad outcomes have the unique all-right suffix from position q+6.
        bad=0 if d>q+6 else 2**(q+6-d)
        weight=0
        for t,v in ((a,va),(b,vb)):
            assert bad<=2**(n-t)
            good_cost=v*2**t
            assert good_cost.denominator==1
            weight+=(2**(n-t)-bad)*int(good_cost)+bad*(2**t-1)
        size+=histcount(d)*weight
    return size

def lower(s):
    q=(s-1).bit_length()
    D=s//2
    err=Q(145*s,192)*(Q(2,2**D)+Q(2**(q+10),2**s))
    return Q(145*s,192)-Q(8951,13104)-err

if __name__=='__main__':
    r=Q(1,2**12)
    start=sum(prob(d)*loss(d) for d in [2,3])
    for d in range(4,16):
        assert loss(d+12)-loss(d)==Q(37,16)
    average=start+sum(prob(d)*(loss(d)/(1-r)+Q(37,16)*r/(1-r)**2) for d in range(4,16))
    print('average loss',average)
    assert average==Q(8951,13104)
    for s in [288,294,300,576]:
        ans=cost(s)
        assert Q(ans,4**s)>lower(s)
        if s==288:
            assert lower(s)>Q(2168169,10000)
            print('four slots, s=288')
            print('minimum',ans)
            with localcontext() as ctx:
                ctx.prec=50
                print('minimum divided by 2^576',Decimal(ans)/Decimal(2**576))
            part=sum(prob(d)*value(s-d,d) for d in range(2,25))
            assert part==Q(14550335909,67108864)
            assert part-Q(435,2**270)>Q(2168169,10000)
            print('weighted ideal, depths 2 through 24',part)
