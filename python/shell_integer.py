"""Second checker, integer ticks, midpoint walk, stack and explicit coordinate labels.
Does not call the Fraction proof checker or use external optimizers.
"""
import sys
import json
from pathlib import Path

D=2**24

def check(obj):
    if obj["kind"]=="nv":
        valid={"23/887":(23,887),"151/5911":(151,5911),"13/500":(13,500),"16/625":(16,625)}
        start=[[(4*D,8*D)],[(0,8*D)]*15]
    elif obj["kind"]=="free":
        valid={"2417385143/100000000000":(2417385143,10**11),"49/2000":(49,2000),"241/10000":(241,10000)}
        start=[[(6*D,6*D)],[(D//2,6*D)],[(0,6*D)]*14]
    else:
        raise ValueError("mode")
    p,q=valid[obj["rate"]]
    stack=[(start,obj["tree"],0)]
    used=set()
    leaves=0
    tight=0
    order=0
    max_depth=0
    max_sparsity=0
    while stack:
        blocks,node,depth=stack.pop()
        if sum(map(len,blocks))!=16 or any(len(set(block))!=1 for block in blocks):
            raise ValueError("multiplicity")
        if type(node) is list:
            cut,x,y=node
            r,t,k=cut
            if any(type(z)!=int for z in cut) or r<0 or r>=len(blocks):
                raise ValueError("malformed")
            a,b=blocks[r][0]
            if not (a<t<b and 1<=k<=len(blocks[r])):
                raise ValueError("cut")
            if r==0:
                l=[[(a,t)]]+[[ (s,min(v,t)) for s,v in block] for block in blocks[1:]]
                if any(s>v for block in l for s,v in block):
                    raise ValueError("empty cell")
                h=[[(t,b)]]+blocks[1:]
            else:
                order+=1
                old=blocks[r]
                l=blocks[:r]+[[(a,t)]*k]+([old[k:]] if old[k:] else [])+blocks[r+1:]
                h=blocks[:r]+([old[:k-1]] if k>1 else [])+[[(t,b)]*len(old[k-1:])]+blocks[r+1:]
            stack.extend(((l,x,depth+1),(h,y,depth+1)))
            continue
        max_depth=max(depth,max_depth)
        leaves+=1
        mass=sum(node.values())
        if mass<=0 or any(type(v)!=int or v<=0 for v in node.values()):
            raise ValueError("nonpositive")
        max_sparsity=max(max_sparsity,len(node))
        pts={0,8*D}
        lattice=[]
        for code,w in node.items():
            n=int(code)
            used.add(n)
            if obj["kind"]=="nv":
                if n<0 or n>126:
                    raise ValueError("byte")
                unit=(n if n<8 else (8+n%8)<<(n//8-1))*(D//1024)
            else:
                if not (0<n<=8*D and n%4==0):
                    raise ValueError("off grid")
                unit=n//2
            ls=[unit*k for k in (0,1,2,3,4,6,8,12)]
            mid=[(a+b)//2 for a,b in zip(ls,ls[1:])]
            pts.update(mid)
            lattice.append((ls,mid,w))
        def difference(x):
            sse=0
            for ls,mid,w in lattice:
                idx=sum(x>=z for z in mid)
                sse+=w*(ls[idx]-x)**2
            return q*sse-p*x*x*mass
        score=0
        for block in blocks:
            a,b=block[0]
            score+=len(block)*max(difference(max(a,min(b,z))) for z in pts)
        if score>0:
            raise ValueError("unproved leaf")
        tight+=int(score==0)
    return dict(leaves=leaves,tight=tight,order=order,depth=max_depth,
                max_support=max_sparsity,used=len(used),first=min(used),last=max(used))

if __name__=="__main__":
    print(json.dumps(check(json.loads(Path(sys.argv[1]).read_bytes()))))
