"""Rational upper bounds for the zero-or-one parity lift. Standard library replay."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement as multisets
from math import factorial, prod
from pathlib import Path
import json, sys

SCALE = 10**7
CASES = [(4,4), (5,4), (6,4), (7,6), (8,4)]
LEWIS = Q(58051852769,10**11)

def multiplicity(t):
    return factorial(len(t))//prod(factorial(n) for n in Counter(t).values())

def model(d,k):
    # Variables for ordered cells sharing the same orbit are identified.
    cost, doubled_max, rows = [], [], []
    def var(weight, cap2):
        cost.append(weight)
        doubled_max.append(cap2)
        return len(cost)-1
    indices = range(k)
    low = {w:var(multiplicity(w),2) for w in multisets(indices,d)}
    high = {(i,w):var(d*multiplicity(w),2)
            for w in multisets(indices,d-1) for i in indices}
    if sum(cost) != (d+1)*k**d: raise ValueError("orbits")
    for others in multisets(indices,d-2):
        bands = [Counter() for _ in range(3*k)]
        for t in range(2*k-1):
            pairs = [(i,t-i) for i in indices if t-i in indices]
            for h in [0,1]:
                # One lower triangle variable pooled over all cells with sum t.
                x = var(0,len(pairs))
                upper = Counter()
                for i,j in pairs:
                    v = (high[(i,tuple(sorted((j,)+others)))] if h else
                         low[tuple(sorted((i,j)+others))])
                    upper[v] += 1
                upper[x] -= 1
                rows.append((upper,len(pairs))) # doubled right hand side
                z = t+h*k
                bands[z][x] += 1+h
                for v,a in upper.items():
                    bands[z+1][v] += (1+h)*a
        rows.extend((r,2*k) for r in bands)
    return cost,doubled_max,rows

def generate(cost,cap,rows):
    # Floating-point discovery only. Every vector is validated in exact arithmetic.
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    i,j,a = zip(*((i,j,a) for i,(r,_) in enumerate(rows) for j,a in r.items()))
    mat = coo_matrix((a,(i,j)), shape=(len(rows),len(cost))).tocsr()
    res = linprog([-v for v in cost], A_ub=mat, b_ub=[b/2 for _,b in rows],
                  bounds=[(0,v/2) for v in cap],method='highs')
    if not res.success: raise ValueError(res.message)
    return [max(0,round(-SCALE*m)) for m in res.ineqlin.marginals]

def verify(cost,cap,rows,y):
    if len(rows)!=len(y) or any(type(q) is not int or q<0 for q in y):
        raise ValueError("row weights")
    residual = [SCALE*c for c in cost]
    total = 0
    for (row,b),q in zip(rows,y):
        total += b*q
        for j,a in row.items(): residual[j] -= a*q
    total += sum(max(0,z)*c for z,c in zip(residual,cap))
    return Q(total,2*SCALE)

def replay():
    for d,k in CASES:
        args = model(d,k)
        file = Path(__file__).with_name(f"dual-{d}-{k}.json")
        if '--generate' in sys.argv:
            y = generate(*args)
            file.write_bytes((json.dumps(y,separators=(',',':'))+'\n').encode())
        bound = verify(*args,json.loads(file.read_bytes())) / k**d
        vol = bound / 2**(d+1)
        if vol >= Q(584,1000)**d: raise ValueError("uniform threshold")
        if d in (4,7,8) and vol >= LEWIS**d: raise ValueError("comparison")
        if verify(*args,[0]*len(args[-1])) != (d+1)*k**d: raise ValueError("zero control")
        print(d,k,len(args[-1]),bound,"rate approx",float(vol)**(1/d),
              "below Lewis",vol < LEWIS**d,flush=True)

if __name__=='__main__': replay()
