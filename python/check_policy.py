"""Independent recomputation at threshold neighbors, exact spike and malformed rows."""
import json
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path


def need(t,msg):
    if not t:
        raise ValueError(msg)


def flat(node,l=4096,r=8191,lo=0,hi=8191):
    if isinstance(node,dict):
        yield l,r,lo,hi,sorted(map(int,node))
    else:
        (axis,z,k),a,b=node
        z//=16384
        if axis:
            yield from flat(a,l,r,lo,z)
            yield from flat(b,l,r,z+1,hi)
        else:
            yield from flat(a,l,z,lo,hi)
            yield from flat(b,z+1,r,lo,hi)


def patterns(cells):
    yield [6848]+[288]*15
    yield [-6848]+[-288]*15
    yield [4095]*16
    yield [8192]+[0]*15
    yield [-32768]*16
    for l,r,lo,hi,opts in cells:
        for m in (l,r):
            for s in (lo,min(m,hi)):
                for i in range(16):
                    row=[m,s]+[min(s,(t*359+m)%5000) for t in range(14)]
                    row=row[i:]+row[:i]
                    yield [a*(-1)**((i+j)%3) for j,a in enumerate(row)]
        for b in opts:
            u=(8+b%8)<<(b//8-1)
            for h in (1,3,5,7,10,14,20):
                mid=h*u//2
                if mid<=min(r,hi):
                    row=[r,min(r,hi),mid,max(mid-1,0),min(mid+1,r,hi)]+[0]*11
                    yield row


def exercise():
    here=Path(__file__).resolve().parent
    root=here.parent
    obj=json.loads((root/"data"/"hardware_shell.json").read_bytes())
    cells=list(flat(obj["tree"]))
    units=[0]
    for j in range(126):
        units.append(units[-1]+2**max(0,j//8-1))
    stream=runpy.run_path(str(here/"stream_ref.py"))
    ids=set()
    def oracle(v):
        m,z=sorted(map(abs,v))[-2:][::-1]
        if not 4096<=m<8192:
            return "ERR"
        (i,opts),=[(i,w) for i,(l,r,lo,hi,w) in enumerate(cells) if l<=m<=r and lo<=z<=hi]
        ids.add(i)
        def code(b):
            levels=[j*units[b] for j in (0,1,2,3,4,6,8,12)]
            bits=0
            loss=0
            for n,a in enumerate(v):
                d,k=min(((abs(a)-x)**2,k) for k,x in enumerate(levels))
                bits+=(k+8*(k!=0 and a<0))<<(4*n)
                loss+=d
            return loss,b,bits
        err,b,bits=min(map(code,opts))
        need(887*err<=23*sum(a*a for a in v),"rate")
        pack=struct.pack("<BHHBBQ",0,0,0,b,b,bits)
        decoded=stream["expand"](pack)
        need(sum((4*x-y)**2 for x,y in zip(v,decoded))==16*err,"pack roundtrip")
        if v==[6848]+15*[288]:
            need(887*err==23*sum(a*a for a in v) and b==56,"exact spike")
        return str(i)+" "+struct.pack("<BQ",b,bits).hex()

    rows=list(patterns(cells))
    raw=b"".join(struct.pack("=16h",*v) for v in rows)
    ref=list(map(oracle,rows))
    need(len(ids)==len(cells)==23,"missed leaf")
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        shutil.copy2(root/"c"/"policy.h",tmp/"policy.h")
        enc_src=tmp/"encode.c"
        shutil.copy2(root/"c"/"encode.c",enc_src)
        def compare(c_path,bin_name):
            exe=tmp/bin_name
            subprocess.run(["gcc","-std=c99","-Wall","-Wextra","-Werror","-pedantic","-O2",
                            "-DCHECK_STREAM","-fsanitize=undefined,bounds-strict","-fno-sanitize-recover=all",
                            "-I",str(tmp),str(c_path),"-o",str(exe)],check=True,timeout=20)
            def run(buf,rc):
                p=subprocess.run([str(exe)],input=buf,capture_output=True,timeout=10)
                need(p.returncode==rc and not p.stderr,"process")
                return p.stdout.decode().splitlines()
            got=run(raw,0)
            need(len(got)==len(ref) and run(raw[:63],2)==got[:1],"frame")
            return next((j for j,(a,b) in enumerate(zip(ref,got)) if a!=b),None)
        need(compare(enc_src,"enc") is None,"C mismatch")
        text=enc_src.read_text()
        need(text.count("2*t>u")==1,"mutation")
        mut_src=tmp/"round-up.c"
        mut_src.write_text(text.replace("2*t>u","2*t>=u"))
        first=compare(mut_src,"round-up")
        need(first is not None,"missed midpoint mutation")
        need(subprocess.check_output([str(tmp/"enc")],input=raw).decode().splitlines()==ref,"recovery")
    return dict(rows=len(rows),leaves=len(ids),rejected=ref.count("ERR"),first_bad_tie=first,
                max_candidates=max(len(c[-1]) for c in cells),recovery=True)


if __name__=="__main__":
    print(json.dumps(exercise()))
