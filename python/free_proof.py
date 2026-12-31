"""Exact verifier for unordered tail counts and fixed-peak subproblems. No search."""
from fractions import Fraction as F
from functools import cache
import json
from pathlib import Path
import sys

D = 1<<24
J = (0,1,2,3,4,6,8,12)
S = [F(0)]
for k in range(126):
    S.append(S[-1]+F(2)**(max(1,k//8)-10))


def need(test, label):
    if not test:
        raise ValueError(label)


def unique(items):
    need(len(dict(items))==len(items),"duplicate")
    return dict(items)


def read(path):
    return json.loads(Path(path).read_bytes(),object_pairs_hook=unique)


@cache
def distance(z,s):
    return min((z-s*j/2)**2 for j in J)


def weights(node,kind):
    need(isinstance(node,dict) and node,"leaf")
    mix={}
    for key,w in node.items():
        k=int(key)
        need(str(k)==key and type(w) is int and w>0,"weight")
        if kind=="nv":
            need(0<=k<=126,"invalid E4M3")
            s=S[k]
        else:
            need(0<k<=8*D,"rational scale")
            s=F(k,D)
        mix[s]=F(w,sum(node.values()))
    return mix


def certify(tree, kind, target, left=None, right=None):
    need(kind in ("nv","free") and 0<target<1,"domain")
    if left is None:
        left,right = ((4,8) if kind=="nv" else (6,6))
    stats=dict(branches=0,leaves=0,tight=0,order=0,checks=0,depth=0)
    def visit(node,groups,d):
        stats["depth"]=max(stats["depth"],d)
        need(sum(n for n,a,b in groups)==16 and all(n>0 and 0<=a<=b for n,a,b in groups),"bad groups")
        if type(node)==dict:
            mix=weights(node,kind)
            points={s*F(j+k,4) for s in mix for j,k in zip(J,J[1:])}
            def defect(x):
                return sum(w*distance(x,s) for s,w in mix.items())-target*x*x
            upper=0
            for n,a,b in groups:
                ends={a,b}|{x for x in points if a<x<b}
                upper+=n*max(map(defect,ends))
                stats["checks"]+=len(ends)
            need(upper<=0,"positive defect")
            stats["tight"]+=int(upper==0)
            stats["leaves"]+=1
            return
        need(type(node)==list and len(node)==3,"unfinished")
        (i,tick,k),low,high=node
        need(all(type(z) is int for z in (i,tick,k)) and 0<=i<len(groups),"index")
        n,a,b=groups[i]
        z=F(tick,D)
        need(a<z<b and 1<=k<=n,"order split")
        stats["branches"]+=1
        if i==0:
            # First slot always contains the peak.
            need(n==1 and all(l<=z for _,l,_ in groups[1:]),"invalid peak cap")
            L=[(1,a,z)]+[(m,l,min(r,z)) for m,l,r in groups[1:]]
            R=[(1,z,b)]+groups[1:]
        else:
            stats["order"]+=1
            def replace(parts):
                return groups[:i]+[g for g in parts if g[0]]+groups[i+1:]
            L=replace([(k,a,z),(n-k,a,b)])
            R=replace([(k-1,a,b),(n-k+1,z,b)])
        visit(low,L,d+1)
        visit(high,R,d+1)
    if kind=="nv":
        groups=[(1,F(left),F(right)),(15,F(0),F(right))]
    else:
        need(left==right==6,"normalization")
        groups=[(1,F(6),F(6)),(1,F(1,2),F(6)),(14,F(0),F(6))]
    visit(tree,groups,0)
    need(stats["branches"]+1==stats["leaves"],"full tree")
    return stats


def lower():
    x,y=F(957,128),F(5,16)
    loss=[(distance(x,s)+15*distance(y,s))/(x*x+15*y*y) for s in S]
    need(min(loss)==F(151,5911),"lower")
    return [b for b,z in enumerate(loss) if z==min(loss)]


def test():
    exact = [[0,957*D//128,1],{"57":2,"58":3},{"57":4,"58":11,"63":5}]
    def replay(t):
        return certify(t,"nv",F(151,5911),F(59,8),F(121,16))
    need(len(lower())==8 and replay(exact)["tight"]==2,"old strip")
    ok = {"56":1}
    a = [[1,D,10],ok,ok]
    need(certify(a,"nv",F(1,2))["order"]==1,"order positive recovery")
    tests=[(["open"],"unfinished"),({"127":1},"invalid E4M3"),({"57":-1},"weight"),
           ([exact[0],exact[2],exact[1]],"positive defect"),
           ([[1,D,16],ok,ok],"order split")]
    for bad,reason in tests:
        try:
            replay(bad)
        except ValueError as exc:
            need(str(exc)==reason,"wrong reason")
        else:
            raise ValueError("missed mutation")
    need(replay(exact)["tight"]==2,"recovery")
    return [r for _,r in tests]


if __name__=="__main__":
    if sys.argv[1:]==["--self-test"]:
        print(json.dumps(test()))
    else:
        o=read(sys.argv[1])
        need(set(o)=={"kind","rate","tree"},"keys")
        print(json.dumps({"stats":certify(o["tree"],o["kind"],F(o["rate"])),"lower":lower()}))
