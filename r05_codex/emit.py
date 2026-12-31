"""Render each closed box as a checked Lean chord certificate."""
import json
from pathlib import Path
from verify import levels, cost, split, cap, validate

def material(box,w):
    rows = [(levels(b,2048),n) for b,n in w]
    def segments(iv):
        lo,hi=iv
        cuts={lo,hi}
        for row,_ in rows:
            cuts.update((a+b)//2 for a,b in zip(row,row[1:]) if 2*lo<a+b<2*hi)
        cuts=sorted(cuts)
        parts=[]
        for l,r in zip(cuts,cuts[1:]):
            codes=[min(range(8),key=lambda j: abs(l+r-2*row[j])) for row,_ in rows]
            parts.append((r,codes))
        return cap(iv,rows,23,887),str(parts)
    pl,ph=box[0]
    sl,sh=box[1]
    assert all(iv==(0,sh) for iv in box[2:])
    cp,pp=segments(box[0])
    cs,ps=segments(box[1])
    ct,pt=segments(box[2])
    return (pl,ph,sl,sh,str(list(map(tuple,w))),cp,cs,ct,pp,ps,pt)

def render(doc):
    validate(doc)
    cases=[]
    def branch(box,node,indent):
        if type(node)==dict:
            i,m=node["split"]
            assert i in (0,1)
            name=["p","s"][i]
            l,r=split(box,i,m)
            return f"by_cases h{m} : {name} ≤ {m}*d\n"+''.join(
                indent+"· "+branch(q,node[tag],indent+"  ") for q,tag in [(l,"le"),(r,"ge")])
        no=len(cases)
        cases.append(material(box,node))
        return f"exact apply{no} d p s t hd n (by omega) (by omega) (by omega) (by omega) tails\n"
    body=branch([(8192,16384)]+[(0,16384)]*15,doc['proof'],"  ")
    out=['import Rows','namespace FP4','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000']
    for i,case in enumerate(cases):
        pl,ph,sl,sh,w,cp,cs,ct,pp,ps,pt=case
        out.append(f"""
def c{i} : Cert := ⟨{pl}, {ph}, {sl}, {sh}, {w}, {cp}, {cs}, {ct},
  {pp},
  {ps},
  {pt}⟩

theorem checked{i} : check c{i} = true := by decide +kernel

theorem apply{i} (d p s : Int) (t : List Int)
    (hd : 0 < d) (n : t.length = 14)
    (pl : {pl}*d ≤ p) (ph : p ≤ {ph}*d) (sl : {sl}*d ≤ s) (sh : s ≤ {sh}*d)
    (tails : ∀ x ∈ t, 0 ≤ x ∧ x ≤ s) : Good d (p::s::t) :=
  leaf c{i} checked{i} d p s t hd n pl ph sl sh tails""")
    out.append("""
theorem hardware_upper (d p s : Int) (t : List Int)
    (hd : 0 < d) (n : t.length = 14)
    (pl : 8192*d ≤ p) (ph : p ≤ 16384*d)
    (sl : 0 ≤ s) (sh : s ≤ p)
    (tails : ∀ x ∈ t, 0 ≤ x ∧ x ≤ s) :
    ∃ b < 127, row b d (p::s::t) ≤ 0 := by
  """+body+"""
#print axioms hardware_upper
end FP4""")
    return "\n".join(out)+"\n"

if __name__=="__main__":
    text=render(json.loads(Path("hardware.json").read_text()))
    Path("lean/Upper.lean").write_text(text)
