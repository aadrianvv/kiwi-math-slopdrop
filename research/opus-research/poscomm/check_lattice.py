# Sanity checks for the finite lattices E(Gamma,F) of the counterexample, on a small instance:
# Gamma_0 = 7-cycle (chromatic number 3, girth 7 > 6), oriented along a proper 3-colouring (R = 3).
# The proof needs far larger parameters; this only tests the stated identities and inequalities.
import numpy as np, itertools
from scipy.optimize import linprog
rng = np.random.default_rng(5); q, R = 7, 3
col = [0,1,0,1,0,1,2]; edges = []
for v in range(q):
    u = (v+1) % q; assert col[u] != col[v]
    edges.append((v,u) if col[v] < col[u] else (u,v))
G = np.zeros((q,q), int)
for x,y in edges: G[x,y] = 1
P = [np.linalg.matrix_power(G,k) for k in range(R+1)]
assert P[R].sum() == 0 and (P[1]+P[2]).max() == 1            # at most one directed path between two vertices
Dsc = (P[0]+P[1]+P[2]) > 0                                   # Dsc[x,z]: z = x or z descendant of x
for x,y in edges:
    for z in range(q):
        if z not in (x,y): assert not (Dsc[x,z] and Dsc[z,y])
def build(s, m, L):
    N = s*m*q; idx = lambda j,i,v: (j*m+i)*q+v
    F = [[idx(j, rng.integers(m), rng.integers(q)) for j in range(s)] for _ in range(L)]
    gens = [{x:1} for x in range(N)]
    def push(g,k):                                            # (C^T)^k g
        out = {}
        for x,c in g.items():
            b, v = divmod(x,q)
            for y in np.nonzero(P[k][v])[0]: out[b*q+int(y)] = out.get(b*q+int(y),0)+c
        return out
    base = [{x:1 for x in S} for S in F]
    K = [push(g,k) for g in base for k in range(R)] + [push(g,k) for g in gens for k in range(R)]
    return N, F, [g for g in K if g], push, idx
def gauge(phi, K):                                            # dual norm of phi >= 0: max <phi,u>, u>=0, <g,u><=1
    sup = [x for x,c in phi.items() if c > 0]
    if not sup: return 0.
    loc = {x:i for i,x in enumerate(sup)}; rows = set()
    for g in K:
        r = tuple(sorted((loc[x],c) for x,c in g.items() if x in loc))
        if r: rows.add(r)
    M = np.zeros((len(rows),len(sup)))
    for i,r in enumerate(rows):
        for j,c in r: M[i,j] = c
    return -linprog(-np.array([phi[x] for x in sup],float), A_ub=M, b_ub=np.ones(len(rows)), method="highs").fun
N, F, K, push, idx = build(6, 12, 40)
print("dim", N, "generators", len(K))
assert max(gauge(push(g,1), K) for g in K) <= 1+1e-9; print("||C|| <= 1: ok")
colsum = np.zeros(N)
for g in K:
    for x,c in g.items(): colsum[x] = max(colsum[x], c)
assert colsum.max() == 1; print("||e_y|| = 1 for all y: ok")
for j in range(6): assert max(sum(c for x,c in g.items() if x//(12*q) == j) for g in K) <= q
print("||1_{Omega_j}|| <= q: ok")
# commutator inequality at edges
n = q
for _ in range(200):
    A, B = rng.random((n,n)), rng.random((n,n)); C = A@B-B@A
    for x,y in edges:
        OD = sum(A[x,z]*B[z,y] for z in range(n) if z not in (x,y))
        assert C[x,y] <= B[x,y]*abs(A[x,x]-A[y,y])+A[x,y]*abs(B[y,y]-B[x,x])+OD+1e-12
print("edge inequality: ok")
# an 'off-word' operator inside the copies must have large norm (Type II mechanism): b(z,y)=1 for one pair z,y, y not below z
pairs = [(z,y) for z in range(q) for y in range(q) if not Dsc[z,y]]
print("lower bound for the norm of the in-copy matching z <- y, y not a descendant of z:")
for s in (7, 28, 70, 140):
    N, F, K, push, idx = build(s, 60, 25); z, y = pairs[0]
    best = max(gauge({x-z+y:1 for x in S if x % q == z}, K) for S in F)
    print("  s =", s, " norm >=", round(best,2))
print("check_lattice: OK")
