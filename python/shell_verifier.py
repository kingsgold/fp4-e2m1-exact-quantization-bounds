"""Independent compact integer proof tree. Does not import the proposer or old checkers.
Cells are evaluated by clipping each transition midpoint; all comparisons use integers.
Input [a,b] in units 2^-24; E2M1 codebook magnitudes in units 1/2.
"""
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

D = 1 << 24
C = [0,1,2,3,4,6,8,12]


def require(cond,reason):
    if not cond:
        raise ValueError(reason)


def unique(pairs):
    require(len(dict(pairs))==len(pairs),"duplicate")
    return dict(pairs)


def read(path):
    return json.loads(Path(path).read_bytes(),object_pairs_hook=unique)


def norm_key(x):
    return str(Q(x,D))


def unit(b):
    require(type(b)==int and 0<=b<=126,"scale")
    return ((8+b%8)<<(b//8-1) if b>=8 else b)*(D//1024)


def sse(x,step):
    return min((x-c*step)**2 for c in C)


def spike():
    x,y=107*(D//16),9*(D//32)
    vals=[]
    for b in range(127):
        vals.append(Q(sse(x,unit(b))+15*sse(y,unit(b)),x*x+15*y*y))
    require(min(vals)==Q(23,887),"new witness")
    return [j for j,v in enumerate(vals) if v==min(vals)]


def verify(obj, domain=(4*D,8*D)):
    require(set(obj)=={"kind","rate","tree"} and obj["kind"]=="nv","format")
    t=Q(obj["rate"])
    require(str(t)==obj["rate"] and 0<t<1,"rate")
    stats=dict(leaves=0,peak_cuts=0,order_cuts=0,depth=0,points=0,support=0)
    attained=[]
    used=set()
    def check(node,boxes,depth):
        stats["depth"]=max(stats["depth"],depth)
        require(sum(count for _,_,count in boxes)==16 and all(0<=a<=b<=8*D and count>0
                                                     for a,b,count in boxes),"domain")
        if isinstance(node,dict):
            require(0<len(node)<=127,"empty leaf")
            steps=[]
            for k,v in node.items():
                require(type(v)==int and v>0,"price")
                j=int(k)
                require(k==str(j),"scale syntax")
                steps.append((unit(j),v))
                used.add(j)
            mass=sum(node.values())
            knots={(i+j)*u//2 for i,j in zip(C,C[1:]) for u,_ in steps}
            def price(x):
                return t.denominator*sum(a*sse(x,u) for u,a in steps)-t.numerator*mass*x*x
            total=0
            hits=[]
            for a,b,count in boxes:
                vals={x:price(x) for x in (knots|{a,b}) if a<=x<=b}
                stats["points"]+=len(vals)
                best=max(vals.values())
                total+=count*best
                hits.append([count,sorted(norm_key(z) for z,v in vals.items() if v==best)])
            require(total<=0,"endpoint violation")
            if total==0:
                attained.append(hits)
            stats["leaves"]+=1
            stats["support"]=max(len(steps),stats["support"])
            return
        require(type(node)==list and len(node)==3 and type(node[0])==list and len(node[0])==3,"hole")
        i,z,k=node[0]
        require(all(type(v)==int for v in (i,z,k)) and 0<=i<len(boxes),"branch type")
        l,r,n=boxes[i]
        require(l<z<r and 1<=k<=n,"branch range")
        if i==0:
            stats["peak_cuts"]+=1
            require(k==n==1,"peak")
            lower=[(l,z,1)]+[(x,min(y,z),m) for x,y,m in boxes[1:]]
            upper=[(z,r,1),*boxes[1:]]
        else:
            stats["order_cuts"]+=1
            def group(a,b,count):
                return [(a,b,count)] if count else []
            lower=boxes[:i]+group(l,z,k)+group(l,r,n-k)+boxes[i+1:]
            upper=boxes[:i]+group(l,r,k-1)+group(z,r,n-k+1)+boxes[i+1:]
        check(node[1],lower,depth+1)
        check(node[2],upper,depth+1)
    a,b=domain
    check(obj["tree"],[(a,b,1),(0,b,15)],0)
    require(stats["leaves"]==1+stats["peak_cuts"]+stats["order_cuts"],"unbalanced")
    return dict(**stats,scales=sorted(used),tight=attained,rate=str(t),witness=spike())


def test():
    old=[[0,957*D//128,1],{"57":2,"58":3},{"57":4,"58":11,"63":5}]
    domain=(59*D//8,121*D//16)
    def run(tree):
        return verify(dict(kind="nv",rate="151/5911",tree=tree),domain)
    positive=run(old)
    require(positive["tight"]==[[[1,["957/128"]],[15,["5/16"]]]]*2,"endpoint equality")
    for k in (1,8,15):
        g=dict(kind="nv",rate="1/2",tree=[[1,D,k],{"56":1},{"56":1}])
        require(verify(g)["order_cuts"]==1,"order recovery")
    tests=[([old[0],old[2],old[1]],"endpoint violation"),(["stop"],"hole"),
           ({"127":1},"scale"),({"57":0},"price"),([[1,D,16],old,old],"branch range")]
    for bad,tag in tests:
        try:
            run(bad)
        except ValueError as e:
            require(str(e)==tag,"diagnosis")
        else:
            raise ValueError("missed mutation")
    require(run(old)==positive,"restoration")
    return dict(rejected=[tag for _,tag in tests],recovered=True)


if __name__=="__main__":
    if sys.argv[1:]==["--self-test"]:
        print(json.dumps(test()))
    else:
        print(json.dumps(verify(read(sys.argv[1]))))
