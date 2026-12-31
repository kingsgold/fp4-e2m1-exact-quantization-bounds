"""Clean sign proof for support in the first affine Walsh 2-flat.
Exact magnitudes in units input/normalizer. No assumption about grid-search optimality.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
import json
import sys
from pathlib import Path


def need(t,msg):
    if not t:
        raise ValueError(msg)


def dist(x):
    z=sorted(map(abs,x))
    e=sum(a*a for a in z)
    codes=(0,1,2,3,4,6,8,12)
    score=F(0)
    best=None
    # Rearrange signs and magnitudes to maximize the nonnegative dot for a fixed norm.
    for ray in combinations_with_replacement(codes,4):
        u=sum(c*c for c in ray)
        if u:
            k=sum(c*t for c,t in zip(ray,z))
            r=F(k*k,u)
            if r>score:
                score,best=r,ray
    return [str(1-score/e),list(best)]


def report(x):
    need(len(x)==4 and all(type(t)==int and 0<=t<=10000 for t in x)
         and sorted(x,reverse=True)==x and x[0]>0,"input shape")
    a,b,c,d=x
    obs=[x]
    for s in (d,-d):
        obs.append([a+b+c+s,a-b+c-s,a+b-c-s,a-b-c+s])
    rows=[dist(t) for t in obs]
    return dict(source=x,projections=rows,loss=str(min(F(v[0]) for v in rows)))


if __name__=="__main__":
    if sys.argv[1:]==["--self-test"]:
        r=report([15,13,2,0])
        need(r["loss"]=="99/20099" and report([1,1,1,1])["loss"]=="0","historical")
        print(json.dumps(r))
    else:
        print(json.dumps(report(json.loads(Path(sys.argv[1]).read_bytes())),sort_keys=True))
