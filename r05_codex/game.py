"""Heuristic column generation for candidate weights. No floating output is trusted."""
import numpy as np
from functools import lru_cache
from fractions import Fraction
from math import lcm

U = 2048*120
B = np.arange(48,97)
scales = (1+(B%8)/8) * 2.**(B//8-7)
codes = np.outer(scales,[0,.5,1,1.5,2,3,4,6])
kinks = np.unique((codes[:,:-1]+codes[:,1:])/2)
V = 151/5911

@lru_cache(maxsize=4096)
def cells(a,b):
    xs = np.r_[a,kinks[(a<kinks)&(kinks<b)],b] if a!=b else np.array([a])
    err = np.min((xs[None,:,None]-codes[:,None,:])**2,axis=2)
    return xs,err

def finite(A):
    # Max sum q subject to (shift-A) q <= 1. Price rows are scale weights.
    r,c=A.shape
    shift=1.+A.max()
    T=np.zeros((r+1,c+r+1))
    T[:-1,:c]=shift-A
    T[:-1,c:-1]=np.eye(r)
    T[:-1,-1]=1
    T[-1,:c]=-1
    basis=np.arange(c,c+r)
    for step in range(300):
        j = T[-1,:-1].argmin()
        if T[-1,j] >= -1e-11:
            q=np.zeros(c+r)
            q[basis]=T[:-1,-1]
            return shift-1/T[-1,-1], T[-1,c:-1]/T[-1,-1],q[:c]/T[-1,-1]
        pos=T[:-1,j]>1e-11
        ratio=np.full(r,np.inf)
        ratio[pos]=T[:-1,-1][pos]/T[:-1,j][pos]
        i=ratio.argmin()
        if not pos[i]:
            raise ArithmeticError('unbounded')
        basis[i]=j
        T[i] /= T[i,j]
        t = T[:,j].copy()
        t[i]=0.
        T-=np.outer(t,T[i])
    raise ArithmeticError('pivot')

def play(box, v=V, debug=False):
    args=[(box.count(pair),*cells(pair[0]/U,pair[1]/U)) for pair in dict.fromkeys(box)]
    idx=np.where((scales>=(box[0][0]/U)*.82/6) & (scales<=(box[0][1]/U)*2.1))[0]
    parts=[(x,n*(e[idx,:]-v*x**2)) for n,x,e in args]
    w=np.zeros(len(idx))
    w[abs(scales[idx]-sum(box[0])/2/U/6).argmin()]=1
    game=[]
    opts=[]
    low=-100.
    for iteration in range(90):
        choice=[(w@d).argmax() for _,d in parts]
        worst=sum(d[:,j] for (_,d),j in zip(parts,choice))
        xs=[float(x[j]) for (x,_),j in zip(parts,choice)]
        if w@worst-low <= 1e-9 or xs in opts:
            if debug:
                print('value',round(w@worst,10),[(int(b),round(float(t),9)) for b,t in zip(B[idx],w) if t>1e-8],[(u,round(float(t),8)) for u,t in zip(opts,q) if t>1e-8])
            return float(w@worst), [(int(b),float(t)) for b,t in zip(B[idx],w) if t>1e-9], [(u,float(t)) for u,t in zip(opts,q) if t>1e-9]
        game.append(worst)
        opts.append(xs)
        low,w,q=finite(np.stack(game,axis=1))
    raise ArithmeticError("iterations")

def point(p,v=V,debug=False):
    return play([(p*U,p*U)]+[(0,p*U)]*15, v, debug)

def rationalize(weights,cap):
    out=[(b,Fraction(t).limit_denominator(cap)) for b,t in weights]
    m=lcm(*(t.denominator for b,t in out))
    return [[b,int(m*t)] for b,t in out if t>0]

if __name__=="__main__":
    vals=sorted([(point(i/128)[0],i) for i in range(512,1025)],reverse=True)
    for val,i in vals[:12]:
        point(i/128,debug=True)
    for i in [4,5,6,7,7.5,8]:
        point(i,debug=True)
