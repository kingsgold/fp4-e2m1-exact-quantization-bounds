"""A strict margin for the SAME hardware tree on rows with a second magnitude >= peak / 12.
Pure endpoint arithmetic at fixed prices, no optimizer. Units: 1/1024.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

D=1<<14
C=(0,1,2,3,4,6,8,12)
T=Q(23,887)


def need(t,tag):
    if not t:
        raise ValueError(tag)


def margin(tree):
    bounds=[]
    def walk(node,l,r,y,z):
        if type(node) is list:
            (j,t,n),left,right=node
            need(t%D==0,"tick")
            t//=D
            if (j,n)==(0,1):
                need(l<t<r and z==r and y==0,"peak")
                walk(left,l,t,0,t)
                walk(right,t,r,0,r)
            else:
                need((j,n)==(1,15) and y==0 and 0<t<z,"tail")
                walk(left,l,r,0,t)
                walk(right,l,r,t,z)
            return
        # Single out the largest non-peak. This covers both order branches.
        ranges=[(1,l,r),(1,max(Q(l,12),y),z),(14,0,z)]
        units={((8+int(k)%8)<<(int(k)//8-1)):w for k,w in node.items()}
        mass=sum(units.values())
        knots={u*(j+k)//2 for u in units for j,k in zip(C,C[1:])}
        def delta(x):
            v=sum(w*min((x-u*j)**2 for j in C) for u,w in units.items())
            return Q(v,mass)-T*x*x
        val=0
        energy=0
        for n,a,b in ranges:
            need(a<=b,"empty")
            val+=n*max(delta(x) for x in knots|{a,b} if a<=x<=b)
            energy+=n*b*b
        need(val<0,"strict")
        bounds.append((T+val/energy,l,r))
    walk(tree,4096,8192,0,8192)
    loss,a,b=max(bounds)
    return dict(upper=str(loss),restricting_band=[a,b],leaves=len(bounds),gap=str(T-loss))


def cross(tree,U):
    # Different decoder: unweighted list of coordinates at scale 1. Explicitly
    # sum the maximum per-lane residuals at U, rather than loss T and an energy cap.
    scales=[Q(0)]
    for b in range(126):
        scales.append(scales[-1]+Q(2)**(max(1,b//8)-10))
    todo=[(tree,Q(4),Q(8),Q(0),Q(8))]
    seen=0
    while todo:
        node,l,r,bot,top=todo.pop()
        if isinstance(node,list):
            (j,t,n),a,b=node
            t=Q(t,2**24)
            if not j:
                todo.extend([(a,l,t,0,t),(b,t,r,0,r)])
            else:
                todo.extend([(a,l,r,0,t),(b,l,r,t,top)])
            continue
        steps=[(scales[int(k)]/2,w) for k,w in node.items()]
        pts={u*j/2 for u,w in steps for j in (1,3,5,7,10,14,20)}
        def value(x):
            return sum(w*(min((x-u*j)**2 for j in C)-U*x*x) for u,w in steps)
        def hi(x,y):
            return max(value(q) for q in pts|{x,y} if x<=q<=y)
        need(hi(l,r)+hi(max(l/12,bot),top)+14*hi(Q(0),top)<=0,"margin replay")
        seen+=1
    return seen


if __name__=="__main__":
    tree=json.loads(Path(sys.argv[1]).read_bytes())["tree"]
    data=margin(tree)
    need(cross(tree,Q(data["upper"]))==data["leaves"],"coverage")
    print(json.dumps(data))
