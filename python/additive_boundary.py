"""Alternate additive-plane proof. Oriented boundary cancellation, not Voronoi membership.
A polygon is triangulated by a fan. The signed sum of boundaries equals the box.
"""
import json
from fractions import Fraction as F
from pathlib import Path
import sys
from collections import defaultdict


def require(t,tag):
    if not t:
        raise ValueError(tag)


def vec(p):
    return (F(p[0],p[2]),F(p[1],p[2]))


def orient(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])


def check(obj):
    delta=defaultdict(int)
    def boundary(poly,sign):
        for p,q in zip(poly,poly[1:]+poly[:1]):
            if p[0]==q[0]:
                line=(None,p[0])
                x,y=p[1],q[1]
            else:
                slope=(q[1]-p[1])/(q[0]-p[0])
                line=(slope,p[1]-slope*p[0])
                x,y=p[0],q[0]
            delta[line,x]+=sign
            delta[line,y]-=sign
    boundary([(F(a),F(c)) for a,c in [(4096,0),(8192,0),(8192,4096),(4096,2048)]],-1)
    scales=[0]
    for k in range(126):
        scales.append(scales[-1]+2**max(0,k//8-1))
    L=F(obj["rate"])
    require(0<L<1,"convexity")
    count=0
    for (b,i,j,k),vertices in obj["cells"]:
        u=scales[b]
        require(0<b<127 and all(c in (0,1,2,3,4,6,8,12) for c in (i,j,k)),"codebook")
        vs=list(map(vec,vertices))
        for x,y in vs:
            e=(x-i*u)**2+(x-y-j*u)**2+(y-k*u)**2
            require(e<=L*(x*x+(x-y)**2+y*y),"triangle vertex")
        for a,c in zip(vs[1:],vs[2:]):
            require(orient(vs[0],a,c)>=0,"triangle orientation")
            boundary([vs[0],a,c],1)
            count+=1
    require(not any(delta.values()),"chain boundary")
    a,c=vec(obj["witness"])
    # Direct transform on each sign choice, allow separate scale on each half.
    row=[a,a-c,c]+[F(0)]*13
    E=sum(z*z for z in row)
    cache={}
    def best(z):
        mag=tuple(sorted(abs(t) for t in z))
        if mag not in cache:
            cache[mag]=min(sum(min((v-u*j)**2 for j in (0,1,2,3,4,6,8,12)) for v in mag) for u in scales)
        return cache[mag]
    trials=[]
    for m in range(8):
        v=[z*(-1)**(m>>i&1) for i,z in enumerate(row)]
        h=[sum(z*(-1)**((i&j).bit_count()) for j,z in enumerate(v))/4 for i in range(16)]
        for w in (v,h):
            trials.append((best(w[:8])+best(w[8:]))/E)
    require(min(trials)==L,"signed minimum")
    return {"triangles":count,"vertices_unique":len({tuple(v) for _,p in obj["cells"] for v in p}),
            "sign_cases":len(trials),"ratio":str(L)}


if __name__=="__main__":
    print(json.dumps(check(json.loads(Path(sys.argv[1]).read_bytes()))))
