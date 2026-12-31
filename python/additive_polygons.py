"""Verify a covering of (1024*A,1024*C) for A=B+C by exact homogeneous arithmetic.
We check disjoint interiors via affine domination, then exact total area. No optimizer.
"""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import sys
import json

C=(0,1,2,3,4,6,8,12)


def need(t,reason):
    if not t:
        raise ValueError(reason)


def form(code):
    b,i,j,k=code
    need(all(type(t)==int for t in code) and 0<b<127 and i in C and j in C and k in C,"code")
    scale=b if b<8 else (8+b%8)<<(b//8-1)
    return (-2*scale*(i+j),2*scale*(j-k),scale*scale*(i*i+j*j+k*k))


def cost(line,point):
    return sum(x*y for x,y in zip(line,point,strict=True))


def point(v):
    x,y,z=v
    need(all(type(t)==int for t in v) and z>0 and gcd(x,y,z)==1,"noncanonical")
    need(4096*z<=x<=8192*z and 0<=2*y<=x,"outside")
    return (x,y,z)


def turn(a,b,c):
    (x,y,z),(s,t,u),(p,q,r)=a,b,c
    return x*(t*r-u*q)+y*(u*p-s*r)+z*(s*q-t*p)


def check(data):
    need(set(data)=={"cells","rate","witness"},"schema")
    cells=data["cells"]
    L=Q(data["rate"])
    need(str(L)==data["rate"] and 0<L<1,"loss range")
    lines=[form(k) for k,_ in cells]
    need(len(set(lines))==len(lines)>0,"duplicate affine form")
    total=Q(0)
    equality=set()
    count=0
    for line,(code,poly) in zip(lines,cells):
        pts=list(map(point,poly))
        need(len(pts)>=3 and len(pts)==len(set(pts)),"vertex count")
        for a,b in zip(pts,pts[1:]+pts[:1]):
            # Every oriented edge supports the whole polygon. All corners on its left.
            need(all(turn(a,b,c)>=0 for c in pts),"winding")
            need(any(turn(a,b,c)>0 for c in pts),"zero area")
            x,y,z=a
            total+=Q(x*b[1]-y*b[0],z*b[2])
            v=cost(line,a)
            need(all(v<=cost(l,a) for l in lines),"overlap")
            E=x*x+(x-y)**2+y*y
            defect=(L.denominator-L.numerator)*E+L.denominator*v*z
            need(defect<=0,"vertex bound")
            if defect==0:
                equality.add(a)
            count+=1
    need(total==(8192**2-4096**2)//2,"area")
    x,y,d=point(data["witness"])
    need((x,y,d) in equality and x<8192*d,"not attained")
    return dict(cells=len(cells),corners=count,twice_area=int(total),tight=sorted(equality),upper=str(L))


def lower(data):
    # Test both coordinate systems: the two halves can each choose any scale.
    x,y,d=point(data["witness"])
    z=[x,x-y,y]
    en=sum(a*a for a in z)
    units=[0]
    for b in range(126):
        units.append(units[-1]+(1<<max(0,b//8-1)))
    opts=[]
    for mult in (1,2):
        loss=[sum(min((a-d*mult*u*c)**2 for c in C) for a in z) for u in units]
        need(Q(min(loss),en)==Q(data["rate"]),"all-scale witness")
        opts.append([b for b,w in enumerate(loss) if w==min(loss)])
    need(Q(data["rate"])>=Q(1,199),"weak result")
    return dict(scales=opts,ratio=data["rate"],amplitudes=[str(Q(a,1024*d)) for a in z])


def self_test():
    need(turn((1,0,1),(2,0,1),(1,1,1))==1,"orientation")
    a,b,c,e=[4096,0,1],[8192,0,1],[8192,4096,1],[4096,2048,1]
    # Use an intentionally coarse one-point code to validate the exact area machinery.
    seed={"cells":[[[56,8,8,0],[a,b,c,e]]],"witness":c,"rate":"1/2"}
    for k,reason in (("repeat","duplicate affine form"),("reverse","winding"),
                     ("weight","code"),("overclaim","vertex bound")):
        q=json.loads(json.dumps(seed))
        if k=="repeat": q["cells"]*=2
        if k=="reverse": q["cells"][0][1].reverse()
        if k=="weight": q["cells"][0][0][0]=127
        if k=="overclaim": q["rate"]="1/100"
        try:
            check(q)
        except ValueError as err:
            need(str(err)==reason,"false diagnosis")
        else:
            raise ValueError("missed "+k)
    # A single exact cell: constant reconstruction (4,4,0), largest loss at (4,2).
    seed["rate"]="1/3"
    seed["witness"]=e
    need(check(seed)["cells"]==1,"positive")
    return "ok"


if __name__=="__main__":
    if sys.argv[1:]==["--self-test"]:
        print(self_test())
    else:
        obj=json.loads(Path(sys.argv[1]).read_bytes())
        print(json.dumps(dict(cover=check(obj),witness=lower(obj))))
