"""Integer upper bounds for clipped FP4 tubes. No sampling or floating point."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import comb, isqrt, lcm
import json
from pathlib import Path

Q=10**6
N=64
DEN=20480
ODD=lcm(*range(1,16,2))
COEF=[(-1)**i*comb(7,i)*(ODD//(2*i+1)) for i in range(8)]

def ceil(a,b):
    return (a+b-1)//b

def sqrt_up(a,b):
    return isqrt((a*Q*Q-1)//b)+1

@lru_cache(None)
def cdf15(z):
    if z>=Q:
        return Q
    h=sum(c*z**(2*i+1)*Q**(14-2*i) for i,c in enumerate(COEF))
    return ceil(h,sum(COEF)*Q**14)

def histogram(d):
    H={(0,0,0):1}
    for _ in range(d):
        T=defaultdict(int)
        for (m,k,t),count in H.items():
            for j in (0,1,2,3,4,6,8,12):
                T[m+j*j,k+(j<=3),t+(j*j if j<=3 else 0)]+=count*(2 if j else 1)
        H=T
    if sum(H.values())!=15**d or H.pop((0,d,0))!=1:
        raise ValueError("count")
    return H

def sum_caps(H,r,alpha):
    # alpha is an upper bound for the projected length of the selected group.
    @lru_cache(None)
    def factor(m,k):
        z = sqrt_up((alpha.numerator*DEN)**2,(2*r*alpha.denominator)**2*m)
        return cdf15(z)**k
    total=0
    for (m,k,t),count in H.items():
        f=Q if t==m else min(Q,ceil(sqrt_up(m,m-t)*factor(m,k),Q**k))
        total+=f*count
    return total

def probabilities():
    H=histogram(16)
    r=1241
    top=sum_caps(H,r,F(1))
    line=F(top,8*Q)*F(r,DEN)**15
    out=[line]
    A=histogram(8)
    for x,branches in [(95,1),(51,2049),(31,4196353)]:
        r=x*10+1
        # Only the smaller projected group needs to be clipped.
        s=sum(sum_caps(A,r,F(22*j,28*N)) for j in range(1,N+1))
        out.append(F(s*(15**8-1)*branches,4*N*Q)*F(r,DEN)**14)
    return out

def calculate():
    probs=probabilities()
    pp=[ceil(p.numerator*10**6,p.denominator) for p in probs]
    p=max(pp)
    bits=1917
    if (7+22*DEN)**120>2**bits*7**120:
        raise ValueError("volume")
    # E[ (7/2)^hits ] versus an entire parameter ball with too many hits.
    n=8192
    def beats(k):
        return 2**(bits+3+k)*(2*10**6+5*p)**n < 7**k*(2*10**6)**n
    l,r=0,n
    while r-l>1:
        m=(l+r)//2
        if beats(m):
            r=m
        else:
            l=m
    if not beats(r) or beats(l):
        raise ValueError("exponential")
    return dict(thresholds=[124,95,51,31],rows=n,dilation_den=DEN,
                angle_bins=N,probabilities_per_million=pp,
                parameter_bits=bits,tilt=[7,2],first_excluded_hits=r,
                guaranteed_misses=n-l)

if __name__=="__main__":
    doc=calculate()
    print(doc)
    Path("rotation.json").write_text(json.dumps(doc,indent=2)+"\n")
