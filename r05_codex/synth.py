"""Produce hardware.json. The exported proof uses only integers."""
import json
from functools import lru_cache
from pathlib import Path
from game import play, rationalize, U
from verify import levels, cap, validate
from math import gcd
from fractions import Fraction
from functools import reduce

def integer_weights(w):
    seen=set()
    for m in range(1,180):
        a=[(b,round(m*t)) for b,t in w if round(m*t)>0]
        if not a: continue
        g=reduce(gcd,(n for b,n in a))
        key=tuple((b,n//g) for b,n in a)
        if key not in seen:
            yield key
            seen.add(key)
    for m in [100,500,1000,10000,10**6]:
        yield rationalize(w,m)

def find(lo,hi,mode):
    a,b=lo*U//64,hi*U//64
    top=U//2 if mode=='small' else b
    second=U//2 if mode=='large' else 0
    box=[(a,b),(second,top)]+[(0,top)]*14
    val,w,pts=play(box,23/887)
    if val>1e-8: return None
    for weights in integer_weights(w):
        rows=[(levels(i,U),n) for i,n in weights]
        z=sum(box.count(iv)*cap(iv,rows,23,887) for iv in set(box))
        if z<0 or z==0 and 428 in (lo,hi): return [list(pair) for pair in weights]
    return None

def leaf(lo,hi,mode):
    if mode!='fork':
        return find(lo,hi,mode)
    small=find(lo,hi,'small')
    if small is None: return
    large=find(lo,hi,'large')
    if large is not None:
        return dict(split=[1,1024],le=small,ge=large)

def grow(lo,end,mode):
    loOK=lo
    hiFail=end+1
    best=None
    while loOK+1<hiFail:
        mid=(loOK+hiFail)//2
        trial=leaf(lo,mid,mode)
        if trial:
            loOK,best=mid,trial
        else:
            hiFail=mid
    if best is None:
        raise ValueError((lo,end,mode))
    print(f"{lo:3}..{loOK:3}",best)
    return loOK,best

def pack(parts):
    if len(parts)==1: return parts[0][1]
    k=len(parts)//2
    return dict(split=[0,parts[k-1][0]*32],le=pack(parts[:k]),ge=pack(parts[k:]))

def build():
    parts=[]
    lo=256
    for end,mode in [(428,'all'),(448,'fork'),(512,'all')]:
        while lo<end:
            lo,w=grow(lo,end,mode)
            parts.append((lo,w))
    doc=dict(unit=2048,row=[214*64]+[9*64]*15,ties=[56,57,65,73],
             lower=[23,887],upper=[23,887],proof=pack(parts))
    print(validate(doc))
    Path("hardware.json").write_text(json.dumps(doc,indent=2)+"\n")

if __name__=='__main__':
    build()
