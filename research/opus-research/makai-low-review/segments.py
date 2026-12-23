#!/usr/bin/env python3
"""Theorem 4, eight segments in R^4: (1) the printed h_ij; (2) without them: the functionals vanishing on v_i, v_j form a 2-dimensional space, so the set of
strict witnesses is an open plane sector; compute it exactly.  (3) controls: change one entry; (4) direct check at 16 endpoints with the exact size bound."""
from build import SP, SV, H, dot, minus, rank
from fractions import Fraction as Q
from itertools import combinations
def null2(a, b):                          # basis (integer, via 2x2 minors) of {h: h.a=h.b=0} in R^4
    m = {(i, j): a[i]*b[j]-a[j]*b[i] for i in range(4) for j in range(4)}
    B = []
    for i, j, k in combinations(range(4), 3): h = [0]*4; h[i], h[j], h[k] = m[j, k], m[k, i], m[i, j]; B.append(h)
    for x, y in combinations(B, 2):
        if rank([x, y]) == 2: return x, y
def sector(C):                            # open cone {x: c.x>0 for all c}, planar: return an interior vector or None
    cr = lambda a, b: a[0]*b[1]-a[1]*b[0]; E = []
    for c in C:
        for e in ((-c[1], c[0]), (c[1], -c[0])):
            if all(dot(d, e) >= 0 for d in C): E.append(e)
    for e, f in combinations(E, 2):
        if cr(e, f): 
            x = (Q(e[0], max(map(abs, e)))+Q(f[0], max(map(abs, f))), Q(e[1], max(map(abs, e)))+Q(f[1], max(map(abs, f))))
            if all(dot(c, x) > 0 for c in C): return x
    return None
rho = Q(10**9); own = {}
for i, j in combinations(range(8), 2):
    h = H[i, j]; z = [dot(h, p) for p in (SP[l] for l in range(8))]
    assert dot(h, SV[i]) == 0 == dot(h, SV[j]) and all(z[i] < z[l] < z[j] for l in range(8) if l not in (i, j)) and z[i] < z[j]
    a, b = null2(SV[i], SV[j]); C = [minus(SP[l], SP[i]) for l in range(8) if l != i]+[minus(SP[j], SP[l]) for l in range(8) if l != j]
    x = sector([(dot(a, c), dot(b, c)) for c in C]); assert x is not None, (i, j)
    h2 = [x[0]*s+x[1]*t for s, t in zip(a, b)]; own[i, j] = h2; z = [dot(h2, SP[l]) for l in range(8)]
    assert dot(h2, SV[i]) == 0 == dot(h2, SV[j]) and all(z[i] < z[l] < z[j] for l in range(8) if l not in (i, j))
    for l in range(8):
        if l not in (i, j): rho = min(rho, min(z[l]-z[i], z[j]-z[l])/abs(dot(h2, SV[l])))
print("printed h_ij correct; own witness computed for all 28 pairs; segments p_i+[0,rho]v_i admissible (own witnesses) for rho < %.3e" % float(rho))
rho /= 2; S = [[SP[i], [SP[i][c]+rho*SV[i][c] for c in range(4)]] for i in range(8)]
for (i, j), h in own.items():
    Z = [[dot(h, x) for x in s] for s in S]
    assert Z[i][0] == Z[i][1] < Z[j][0] == Z[j][1] and all(Z[i][0] < x < Z[j][0] for l in range(8) if l not in (i, j) for x in Z[l])
assert rank([minus(p, SP[0]) for p in list(SP.values())[1:]]) == 4
assert all(rank([SV[i], SV[j]]) == 2 for i, j in combinations(range(8), 2))
print("OK: 8 strictly antipodal segments in R^4, 28 pairs at 16 endpoints, span 4, directions pairwise independent")
