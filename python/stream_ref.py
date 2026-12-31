"""Public test patterns and exact decoding by four linear stages."""
import struct

def vectors():
    def row(flag,pre,post,a,b,bits):
        return struct.pack("<BHHBBQ",flag,pre,post,a,b,bits)
    all7=int("7"*16,16)
    peak=row(1,0,0,126,126,all7)
    yield peak+peak
    for s in range(127):
        for i in range(16):
            code=(all7//7)*i
            yield row(i&1,1<<i,0xa501,s,126-s,code)+row(1-i%2,17,1<<i,s,s,~code&((1<<64)-1))
    for s in range(127,256):
        yield peak+row(0,0,0,s,0,0)
        yield row(1,1,0,0,s,0)+peak
    yield row(2,0,0,0,0,0)+peak
    state=117
    def next32():
        nonlocal state
        state=(1664525*state+1013904223)%2**32
        return state
    def random_row():
        return row(next32()>>31,next32()>>16,next32()>>16,next32()%127,next32()%127,
                   next32()*2**32+next32())
    for _ in range(1024):
        yield random_row()+random_row()


def expand(buf):
    flag,p,q,a,b,bits=struct.unpack("<BHHBBQ",buf)
    if flag>1 or max(a,b)>=127:
        return None
    scales=[0]
    for k in range(max(a,b)):
        scales.append(scales[-1]+2**max(0,k//8-1))
    z=[]
    for i in range(16):
        n=bits%16
        bits//=16
        j=(0,1,2,3,4,6,8,12)[n%8]
        z.append(scales[a if i<8 else b]*j*(-1)**(n//8+(q>>i&1)))
    if flag:
        for step in [1,2,4,8]:
            z=[z[i-step]-z[i] if (i&step) else z[i]+z[i+step] for i in range(16)]
    else:
        z=[4*x for x in z]
    return [v*(-1)**(p>>i&1) for i,v in enumerate(z)]


def reference(pair):
    a,b=expand(pair[:15]),expand(pair[15:])
    if a is None or b is None:
        return "ERR"
    return " ".join(map(str,[sum(x*y for x,y in zip(a,b)),*a,*b]))


def summarize(lines):
    totals=[0]*33
    for i,line in enumerate(lines,1):
        if line!="ERR":
            for j,z in enumerate(line.split()):
                totals[j]+=i*int(z)
    return dict(records=len(lines),rejected=lines.count("ERR"),column_sums=totals)
