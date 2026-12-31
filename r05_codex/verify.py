"""Verifier for weighted hardware scale certificates on sorted boxes.
A box has 16 [lo,hi] pairs, in decreasing coordinate order.
All magnitude coordinates use the declared units per one.
"""
import json
from pathlib import Path

J = [0, 1, 2, 3, 4, 6, 8, 12]

def require(ok, name):
    if not ok:
        raise ValueError(name)

def nat(x):
    return type(x) is int and x >= 0

def levels(b, unit):
    require(nat(b) and b < 127, "scale")
    exp, man = divmod(b, 8)
    s = man if exp == 0 else (man + 8) << (exp-1)
    return [s*j*(unit//1024) for j in J]

def cost(x, row):
    return min((x-y)**2 for y in row)

def lower(doc):
    unit = doc['unit']
    w = doc['row']
    require(nat(unit) and unit and unit%2048 == 0, "units")
    require(len(w) == 16 and all(map(nat,w)) and 4*unit <= max(w) < 8*unit, "row")
    vals = [sum(cost(x,levels(b,unit)) for x in w) for b in range(127)]
    norm = sum(x*x for x in w)
    ties = [b for b,v in enumerate(vals) if v == min(vals)]
    require(ties == doc['ties'], "ties")
    num,den = doc['lower']
    require(nat(num) and nat(den) and den>num and min(vals)*den == num*norm, "witness")
    return ties

def cap(interval, mixture, num, den):
    lo,hi = interval
    points = {lo,hi}
    for row,_ in mixture:
        for a,b in zip(row,row[1:]):
            m = (a+b)//2
            if lo < m < hi:
                points.add(m)
    return max(sum(w*(den*cost(x,row) - num*x*x) for row,w in mixture) for x in points)

def split(box, i, m):
    lo,hi=box[i]
    require(nat(m) and lo<m<hi, "cut")
    # descending row: if x_i <= m all subsequent entries satisfy this too
    left = [(a,min(b,m) if k>=i else b) for k,(a,b) in enumerate(box)]
    right = [(max(a,m) if k<=i else a,b) for k,(a,b) in enumerate(box)]
    return left,right

def validate(doc):
    lower(doc)
    num,den = doc['upper']
    unit = doc['unit']
    require(nat(num) and nat(den) and 0<num<den, "target")
    require(num*doc['lower'][1]>=den*doc['lower'][0], "order")
    stack = [([(4*unit,8*unit)]+[(0,8*unit)]*15, doc['proof'])]
    leaves=0
    equality=0
    while stack:
        box,node=stack.pop()
        if type(node) is dict and set(node)=={'split','le','ge'}:
            i,m=node['split']
            require(nat(i) and i<16, "index")
            left,right=split(box,i,m)
            stack.extend([(left,node['le']),(right,node['ge'])])
        else:
            require(type(node) is list and len(node)>0, "weights")
            mix = [(levels(b,unit),w) for b,w in node]
            require(all(nat(w) and w>0 for _,w in mix), "sign")
            slack = sum(box.count(q)*cap(q,mix,num,den) for q in set(box))
            require(slack<=0, f"leaf {leaves} excess {slack} box {box}")
            leaves+=1
            equality+=slack==0
    return leaves,equality

if __name__ == '__main__':
    data=json.loads(Path("hardware.json").read_text())
    print("ties",lower(data),"leaves, tight",validate(data))
