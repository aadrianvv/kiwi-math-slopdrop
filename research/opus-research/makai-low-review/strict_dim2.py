#!/usr/bin/env python3
"""At most 3 strictly antipodal sets of codimension 2 (any k).  Suppose A_0..A_3 strict, f_ij(p_i)=0, f_ij(p_j)=1, f_ji=1-f_ij.
For fixed i the 3x3 matrix M_i = (f_ij(p_l))_{j,l != i} has unit diagonal, other entries in (0,1), and rank <= 2, so det M_i = 0.
The 12 numbers f_ij(p_l) (i<j, l != i,j) are free variables in (0,1); D = sum_i det M_i is multilinear in them (checked), so D is a
strictly positive average of its values at the 2^12 cube vertices.  All these are >= 0 and some are > 0, so D > 0: contradiction."""
from itertools import combinations, product, permutations
var = {}
for i, j in combinations(range(4), 2):
    for l in range(4):
        if l not in (i, j): var[i, j, l] = len(var)
def e(i, j, l):                       # entry f_ij(p_l) as polynomial {frozenset(vars): coeff}
    if j == l: return {(): 1}
    return {(var[i, j, l],): 1} if i < j else {(): 1, (var[j, i, l],): -1}
def mul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items(): k = tuple(sorted(a+b)); r[k] = r.get(k, 0)+x*y
    return r
D = {}
for i in range(4):
    J = [j for j in range(4) if j != i]
    for s in permutations(range(3)):
        sg = 1
        for a, b in combinations(range(3), 2): sg *= -1 if s[a] > s[b] else 1
        t = {(): sg}
        for a in range(3): t = mul(t, e(i, J[a], J[s[a]]))
        for k, x in t.items(): D[k] = D.get(k, 0)+x
assert all(len(set(k)) == len(k) for k in D)          # multilinear
vals = [sum(c for k, c in D.items() if all(x[a] for a in k)) for x in product((0, 1), repeat=12)]
assert min(vals) == 0 and max(vals) > 0
print("OK: D multilinear, min over 4096 vertices = %d, max = %d; hence no 4 strictly antipodal sets of codimension 2" % (min(vals), max(vals)))
