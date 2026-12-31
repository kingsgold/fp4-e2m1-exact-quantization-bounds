"""No optimization: verify specific rational rows against the entire finite table."""
from fractions import Fraction as Q
import json
import sys

def one(x,tail):
    M=Q(x)
    row=[M]+list(map(Q,tail))
    if len(row)!=16 or not 4<=M<8 or max(map(abs,row))!=M:
        raise ValueError("bad row")
    sets=set(row)
    pairs=[(v,row.count(v)) for v in sets]
    E=sum(v*v*n for v,n in pairs)
    loss=[]
    for b in range(127):
        u=Q((b if b<8 else (8+b%8)<<(b//8-1)),1024)
        ss=sum(n*min((v-j*u)**2 for j in (0,1,2,3,4,6,8,12)) for v,n in pairs)
        loss.append(ss/E)
    return dict(peak=str(M),tails=list(map(str,row[1:])),ratio=str(min(loss)),
                scales=[i for i,v in enumerate(loss) if v==min(loss)])

if __name__=="__main__":
    print(json.dumps(one(sys.argv[1],sys.argv[2:]),sort_keys=True))
