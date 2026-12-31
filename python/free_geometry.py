"""Integer enclosures and finite cardinality budgets, without floating point."""
from fractions import Fraction as Q
from math import isqrt
import json

def need(t,s):
    if not t:
        raise ValueError(s)


def check():
    M=10**26
    lo=[]
    hi=[]
    for n in range(145,160):
        a=isqrt(n*M*M)
        b=isqrt((n-1)*M*M)
        need(b*b<=(n-1)*M*M<(b+1)**2 and a*a<=n*M*M<(a+1)**2,"sqrt")
        lo.append(Q(a-b-1,M))
        hi.append(Q(a-b+1,M))
    Bmin,Bmax=[sum(y*y for y in vec) for vec in (lo,hi)]
    need(Bmax<Q(1,36) and hi[0]<Q(1,24) and lo[-1]>0 and
         all(x>y for x,y in zip(lo,hi[1:])),"cone")
    L,R=Bmin/(1+Bmin),Bmax/(1+Bmax)
    need(int(L*10**16)==int(R*10**16)==241738514393461 and L>Q(2417385143,10**11),"enclosure")
    # Every encode-first preconditioner maps the original shell into 1 <= M' < 32.
    S=[0]
    for b in range(126):
        S.append(S[-1]+(1<<max(0,b//8-1)))
    for b in range(47,80):
        for k in range(-2,3):
            need(Q(2)**k*S[b]==S[b+8*k],"upper shift")
    for b in range(127):
        for k in range(3):
            need(S[b]<=512*2**k or S[b-8*k]*2**k==S[b],"lower shift")
    need(S[24]==32 and S[96]==16384,"scale endpoints")
    for a,b in zip(S[8:126],S[9:127]):
        need(0<a<b and 8*b<=9*a,"relative gap")
    for j in range(-2,3):
        f=Q(2)**j
        mapped={n/f for n in S if 32<=n/f<=16384}
        need(mapped==set(S[24:97]),"scale bijection")
    need(Q(29**2,16*32**2)>Q(3,100) and 159*9**2<144*16**2,"exclusions")
    hUpper=(1+288*R)/289
    need(hUpper<Q(3,100),"fallback upper")
    # 15 nonnegative/sign choices per coordinate after signed zeros identified.
    h=2**16//(16*2)
    planes=((15**8-1)//2)**2
    caps=[]
    for k,q,paths in ((125,15,1),(96,14,1),(52,14,h+1),(32,14,h*h+h+1)):
        count=paths*(planes if q==14 else (15**16-1)//2)
        p=Q(k,2048)**q / (4 if q==15 else 1)
        need(2*count*p*Q(1001,1000)<1,"tube budget")
        caps.append({"threshold":str(Q(k-1,2048)**2),"paths":paths})
    need(4*256*5040*16 < 15*3*2027025,"sphere cap constant")
    need(32*2048==2**16 and 4*(32*2048)**256==2**4098,"net")
    need(2**1078<7**384 and 4**8192 * 2**4098 < 7**7296,"fund")
    need(7**7295<=4**8192 * 2**4098,"integer cutoff")
    # Recover the arbitrary-sign obstruction by testing all 16 signed H4 inputs.
    for mask in range(16):
        x=[(-1)**(mask>>i&1)*z for i,z in enumerate((15,13,2,0))]
        y=[sum(z*(-1)**((i&j).bit_count()) for i,z in enumerate(x)) for j in range(4)]
        need(sorted(map(abs,y))==[0,4,26,30],"mask orbit")
    return dict(floor_cone_1e16=int(L*10**16),ceil_hardware_fallback_1e16=1+int(hUpper*10**16),
                upper_shifts=165,lower_shifts=381,full_bijections=5,
                satisfied_at_most=7295,rows=8192,failures=897,caps=caps)

if __name__=="__main__":
    print(json.dumps(check()))
