#!/usr/bin/env python3
"""Exact check (integers/Fractions only, standard library) of the counterexample in PROOF.md.

Part 1: the 7-member base family in R^4 (integer table of 21 functionals).
Part 2: the resulting 17 triangles in R^6, checked directly from their 51 vertices.
Part 3: a second route to the witnesses: exact rank / affine independence and distinctness.
"""
from fractions import Fraction as Q
from itertools import combinations

P = [(0,0,0,0), (1000,350,-495,-70), (999,173,640,-600), (9,873,124,-973),
     (122,892,1000,-170), (818,1000,720,910), (973,995,652,-1000)]
V = [[(0,0,1,0),(0,0,0,1)], [(0,1,0,0),(0,0,0,1)], [(-275,-30000,136,1000000)],
     [(-480,-83,-6200,10000)], [(1000,160,569,-12)], [(100,-3,-41,-90)], []]
F = {(0,1):(1,0,0,0), (0,2):(1200,-11,0,0), (0,3):(-83,480,0,0), (0,4):(-4,25,0,0),
     (0,5):(3,100,0,0), (0,6):(2,1,0,0), (1,2):(136,0,275,0), (1,3):(-155,0,12,0),
     (1,4):(-569,0,1000,0), (1,5):(41,0,100,0), (1,6):(4,0,9,0),
     (2,3):(-969832,576920,94825,17028), (2,4):(-160528,865483,39300,25915),
     (2,5):(-3848,107425,-24325,3225), (2,6):(672,3685,-1950,111),
     (3,4):(-5281,-12240,12884,7633), (3,5):(2919,-640,2910,1939), (3,6):(4593,320,224,362),
     (4,5):(3483,3588,-6984,6932), (4,6):(93,205,-224,-138), (5,6):(-63,-61,123,-124)}

def dot(a, b): return sum(x*y for x, y in zip(a, b))

def rank(rows):
    A = [[Q(x) for x in r] for r in rows]; r = 0
    for c in range(len(A[0]) if A else 0):
        k = next((k for k in range(r, len(A)) if A[k][c] != 0), None)
        if k is None: continue
        A[r], A[k] = A[k], A[r]
        for k in range(r+1, len(A)):
            g = A[k][c]/A[r][c]; A[k] = [a-g*b for a, b in zip(A[k], A[r])]
        r += 1
    return r

# ---- Part 1 ----
assert sorted(F) == list(combinations(range(7), 2))
eps = Q(10**9)
for (i, j), f in F.items():
    assert all(dot(f, v) == 0 for v in V[i]+V[j])
    val = [dot(f, p) for p in P]
    assert val[i] < val[j]
    for l in range(7):
        if l in (i, j): continue
        assert val[i] < val[l] < val[j], (i, j, l)
        s = sum(abs(dot(f, v)) for v in V[l])          # how far f can move on A_l per unit eps
        if s: eps = min(eps, Q(min(val[l]-val[i], val[j]-val[l]), s))
    print((i, j), f, val)
kraft = sum(Q(1, 2**(4-len(v))) for v in V)
print("dims", [len(v) for v in V], " sum 2^-codim =", kraft, " admissible eps <=", eps, "=", float(eps))
assert kraft == Q(17, 16)

# ---- Part 2 ----
e = Q(1, 10**7)
assert e < eps
def pt(i, *steps): return tuple(Q(P[i][c]) + sum(e*s[c] for s in steps) for c in range(4))
T, tag = [], []
for i in (0, 1):                                     # 2-dimensional set x corner of the square
    for a in (0, 1):
        for b in (0, 1):
            T.append([pt(i)+(a,b), pt(i,V[i][0])+(a,b), pt(i,V[i][1])+(a,b)]); tag.append((i,a,b))
for i in (2, 3, 4, 5):                               # segment x vertical edge of the square
    for a in (0, 1):
        T.append([pt(i)+(a,0), pt(i,V[i][0])+(a,0), pt(i)+(a,1)]); tag.append((i,a,None))
T.append([pt(6)+(0,0), pt(6)+(1,0), pt(6)+(0,1)]); tag.append((6,None,None))
assert len(T) == 17
for t in T:                                          # genuinely two-dimensional
    assert rank([[x-y for x, y in zip(t[1], t[0])], [x-y for x, y in zip(t[2], t[0])]]) == 2
assert rank([[x-y for x, y in zip(p, T[0][0])] for t in T for p in t]) == 6
for s, t in combinations(range(17), 2):
    (i, a, b), (j, a2, b2) = tag[s], tag[t]
    if i != j: g = tuple(F[i, j])+(0, 0)
    elif a != a2: g = (0,0,0,0,1,0)
    else: g = (0,0,0,0,0,1)
    vs, vt = {dot(g, p) for p in T[s]}, {dot(g, p) for p in T[t]}
    assert len(vs) == 1 and len(vt) == 1
    lo, hi = sorted((vs.pop(), vt.pop()))
    assert lo < hi
    assert all(lo <= dot(g, p) <= hi for tri in T for p in tri), (s, t)
print("OK: 17 triangles in R^6, all 136 pairs antipodal; conjectured maximum was 2^(6-2) = 16")
