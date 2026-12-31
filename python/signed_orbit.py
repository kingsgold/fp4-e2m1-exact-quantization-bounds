"""Direct H16 integer image for every sign assignment; no ray enumerator."""
from fractions import Fraction as Q
from pathlib import Path
from functools import cache
import sys
import json

cuts=[1,3,5,7,10,14,20]
levels=(0,1,2,3,4,6,8,12)
steps=[0]
for b in range(126):
    steps.append(steps[-1]+(1<<max(0,b//8-1)))


@cache
def free(v):
    # Free real p>=0 in units of the row integers.
    bounds=sorted({Q(0)}|{Q(2*z,t) for z in v for t in cuts})
    best=sum(z*z for z in v)
    for a,b in zip(bounds,bounds[1:]):
        k=[levels[sum((a+b)*t<4*z for t in cuts)] for z in v]
        den=sum(j*j for j in k)
        if den:
            s=Q(sum(j*z for j,z in zip(k,v)),den)
            p=max(a,min(s,b))
            best=min(best,sum((p*j-z)**2 for j,z in zip(k,v)))
    return best


@cache
def grid(v,f):
    # Values are 1/4 times normalized input prefactor f in original units.
    def e(s):
        return sum(min((x*f*256-s*j)**2 for j in levels) for x in v)
    return min(e(s) for s in steps)/Q((f*256)**2)


def verify(x,expected,f):
    if len(x)!=4 or any(type(z)!=int for z in x) or not 4<=max(map(abs,x))*f<8:
        raise ValueError("domain")
    cases=[]
    for m in range(16):
        w=[a*(-1)**(m>>i&1) for i,a in enumerate(x)]
        orig=[4*z for z in w]+12*[0]
        image=[sum((-1)**((i&j).bit_count())*v for j,v in enumerate(w)) for i in range(16)]
        norm=sum(z*z for z in orig)
        if norm!=sum(z*z for z in image):
            raise ValueError("transform")
        for v in (orig,image):
            left,right=[tuple(sorted(abs(t) for t in u)) for u in (v[:8],v[8:])]
            if len(set(map(abs,v)))>5:
                raise ValueError("not a 2-flat")
            unscaled=(free(left)+free(right))/norm
            hw=(grid(left,f)+grid(right,f))/norm
            if not unscaled<=hw:
                raise ValueError("scale order")
            cases.append((unscaled,hw))
    rate=min(t[0] for t in cases)
    if str(rate)!=expected:
        raise ValueError("signed mismatch")
    return dict(masks=16,branches=len(cases),free=str(rate),grid=str(min(t[1] for t in cases)),
                prefactor=str(f),strict=rate>Q(99,20099))


if __name__=="__main__":
    r=json.loads(Path(sys.argv[1]).read_bytes())
    print(json.dumps(verify(r["source"],r["loss"],Q(sys.argv[2]))))
