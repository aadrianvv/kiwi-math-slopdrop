#!/usr/bin/env python3
"""Exact checks (integers / Fractions, standard library only) for the strict counterexample in PROOF.md, Part C.
 1. the 7-member base family in R^4 (table of ../makai/PROOF.md) and the extra vectors g_i, w_i of Lemma 2;
 2. the counting inequalities;
 3. the whole construction, carried out explicitly and checked at every vertex for every pair, in small instances
    (these are below the bound 2^t: they test the lemmas, they are not counterexamples themselves).
Run: python3 verify_strict.py [big]     (about 10 s; 'big' adds a 48-member instance, a few minutes)"""
import sys
from fractions import Fraction as Q
from itertools import combinations, product

P = [(0,0,0,0), (1000,350,-495,-70), (999,173,640,-600), (9,873,124,-973), (122,892,1000,-170), (818,1000,720,910), (973,995,652,-1000)]
v = [(0,0,1,0), (0,1,0,0), (-275,-30000,136,1000000), (-480,-83,-6200,10000), (1000,160,569,-12), (100,-3,-41,-90)]
V1 = [[(0,0,0,1)], [(0,0,0,1)], [], [], [], [], []]            # V_i = <v_i> + V1_i  (V_6 = 0)
dim = [2, 2, 1, 1, 1, 1, 0]
F = {(0,1):(1,0,0,0), (0,2):(1200,-11,0,0), (0,3):(-83,480,0,0), (0,4):(-4,25,0,0), (0,5):(3,100,0,0), (0,6):(2,1,0,0),
     (1,2):(136,0,275,0), (1,3):(-155,0,12,0), (1,4):(-569,0,1000,0), (1,5):(41,0,100,0), (1,6):(4,0,9,0),
     (2,3):(-969832,576920,94825,17028), (2,4):(-160528,865483,39300,25915), (2,5):(-3848,107425,-24325,3225), (2,6):(672,3685,-1950,111),
     (3,4):(-5281,-12240,12884,7633), (3,5):(2919,-640,2910,1939), (3,6):(4593,320,224,362),
     (4,5):(3483,3588,-6984,6932), (4,6):(93,205,-224,-138), (5,6):(-63,-61,123,-124)}
g = [(322,-3,0,0), (-1193,0,-1,0), (-6624,3897,650,115), (56,40,129,83), (89,202,-216,-132), (-10,8,-14,-5), (63,61,-123,124)]
w = [(3,322,-191,-191), (-1,-706,1193,-706), (0,5,-39,51), (6,-7,6,-10), (12,-6,-8,12), (-5,-5,0,2)]

def dot(a, b): return sum(x*y for x, y in zip(a, b))
def sub(a, b): return tuple(x-y for x, y in zip(a, b))
def neg(a): return tuple(-x for x in a)
def f0(i, j): return F[i, j] if i < j else neg(F[j, i])        # minimal at i, maximal at j

def rref(rows):
    A = [[Q(x) for x in r] for r in rows]; piv = []; r = 0
    for c in range(len(A[0]) if A else 0):
        k = next((k for k in range(r, len(A)) if A[k][c] != 0), None)
        if k is None: continue
        A[r], A[k] = A[k], A[r]; t = A[r][c]; A[r] = [x/t for x in A[r]]
        for k in range(len(A)):
            if k != r and A[k][c] != 0: t = A[k][c]; A[k] = [x-t*y for x, y in zip(A[k], A[r])]
        piv.append(c); r += 1
    return A[:r], piv
def rank(rows): return len(rref(rows)[1]) if rows else 0

# ---- 1. base family and Lemma 2 ----
for i, j in combinations(range(7), 2):
    f = F[i, j]; val = [dot(f, p) for p in P]
    for l in (i, j):
        if l < 6: assert dot(f, v[l]) == 0 and all(dot(f, x) == 0 for x in V1[l])
    assert all(val[i] < val[l] < val[j] for l in range(7) if l not in (i, j)) and val[i] < val[j]
for i in range(7):
    assert all(dot(g[i], sub(P[l], P[i])) > 0 for l in range(7) if l != i)
    if i < 6:
        assert dot(g[i], v[i]) == dot(g[i], w[i]) == 0 and all(dot(g[i], x) == 0 for x in V1[i])
        assert all(dot(f0(i, j), w[i]) > 0 for j in range(7) if j != i)
for i, j in combinations(range(6), 2):      # dimension of V_i(t)+V_j(s) near 0: lower bound from (0,0), upper bound from the common e4
    assert rank([v[i], v[j]]+V1[i]+V1[j]) == (3 if (i, j) == (0, 1) else dim[i]+dim[j])
print("1. base family strict (21 pairs); g_i, w_i satisfy (a)-(c) of Lemma 2")

# ---- 2. counting ----
def powers(R):
    A = [1]
    for r in range(1, R+1):
        B = [0]*(len(A)+2)
        for i, a in enumerate(A):
            for j, b in enumerate((1, 4, 2)): B[i+j] += a*b
        A = B; yield r, A
def S(r, lo, k, tab={}):                    # sum_{a=lo}^{k} 2^{a-lo} [x^a](1+4x+2x^2)^r
    if not tab: tab.update(powers(60))
    A = tab[r]; return sum(A[a] << (a-lo) for a in range(lo, min(k, len(A)-1)+1))
assert S(1, 0, 2) == 17
for r in range(1, 30): assert S(r, 0, 2*r) == 17**r
s = S(12, 0, 21); assert s > 2**49; print("2. S(12;0,21) = %d = %.4f * 2^49" % (s, s/2**49))
s = S(12, 13, 21); assert s > 2**36; print("   S(12;13,21) = %d = %.4f * 2^36" % (s, s/2**36))
assert all(S(r, lo, k) <= 2**(4*r-lo+(lo<k)) for r in range(1, 61) for k in range(0, 21) for lo in range(0, k+1))
print("   no excess for k <= 20 with r <= 60 blocks (so k = 21 is the first value reached by this method)")
s = S(37, 52, 52); assert s > 2**96; print("   exact composition: S(37;52,52) = %.4f * 2^96" % (s/2**96))

# ---- 3. explicit construction ----
def ann_proj(f, rows):                      # orthogonal projection of f to the annihilator of the rows
    A, _ = rref(rows)
    if not A: return tuple(Q(x) for x in f)
    G = [[dot(a, b) for b in A]+[dot(a, f)] for a in A]; R, piv = rref(G); c = [R[k][-1] for k in range(len(A))]
    return tuple(Q(f[x])-sum(c[k]*A[k][x] for k in range(len(A))) for x in range(len(f)))

def pos(i, t): return tuple(Q(x) for x in P[i]) if i == 6 else tuple(P[i][c]+t*v[i][c]+t*t*Q(w[i][c], 2) for c in range(4))
def dirs(i, t): return [] if i == 6 else [tuple(v[i][c]+t*w[i][c] for c in range(4))]+V1[i]

def build(r, lo, k, delta):
    """frames (p, V) of the members (I, x), sorted by decreasing a(I)"""
    c = k-lo; mem = []
    for I in product(range(7), repeat=r):
        a = sum(dim[i] for i in I)
        if lo <= a <= k: mem += [(I, x) for x in product((0, 1), repeat=a-lo)]
    mem.sort(key=lambda m: -len(m[1]))
    assert len(mem) == S(r, lo, k)
    n = 4*r+c; out = []
    for num, (I, x) in enumerate(mem, 1):
        t = delta*Q(num, len(mem)); p = (); Vs = []
        for s, i in enumerate(I):
            p += pos(i, t); Vs += [(0,)*(4*s)+tuple(d)+(0,)*(n-4*s-4) for d in dirs(i, t)]
        p += tuple(Q(e) for e in x)+(Q(1, 2),)*(c-len(x))
        Vs += [tuple(int(q == 4*r+e) for q in range(n)) for e in range(len(x), c)]
        assert len(Vs) == k == rank(Vs); out.append((I, x, t, p, Vs))
    return n, out

def functionals(r, n, A, B):
    """A earlier, B later: f minimal at B, maximal at A; g exposes B among its ties; both constant on A and B"""
    (I, x, t, p, _), (J, y, u, q, _) = A, B
    D = [s for s in range(r) if I[s] != J[s]]; f = [Q(0)]*n; h = [Q(0)]*n
    if D:
        for s in D: f[4*s:4*s+4] = ann_proj(f0(J[s], I[s]), dirs(I[s], t)+dirs(J[s], u))
    else:
        e = next(e for e in range(len(x)) if x[e] != y[e]); f[4*r+e] = Q(1 if y[e] == 0 else -1)
    if all(J[s] == 6 for s in D):
        for s in range(r):
            if s not in D: h[4*s:4*s+4] = [Q(z) for z in g[J[s]]]
        for e in range(len(y)): h[4*r+e] = Q(1 if y[e] == 0 else -1)
    W = dot(f, sub(p, q)); assert W > 0
    return [z/W for z in f], h

def strictify(r, n, fr, FG, th, ka):
    M = len(fr); c = tuple(sum(m[3][z] for m in fr)/M for z in range(n)); b = [th*ka**l for l in range(M)]
    q = [tuple(p+b[l]**2*(c0-p) for p, c0 in zip(fr[l][3], c))+(b[l],) for l in range(M)]
    G = max(abs(dot(h, sub(x[3], y[3]))) for (_, h) in FG.values() for x in fr for y in fr) if M < 30 else max(abs(dot(h, x[3])) for (_, h) in FG.values() for x in fr)*2
    C = 4*(2+3*G); Fs = {}
    for (i, j), (f, h) in FG.items():
        Fs[i, j] = tuple(z+b[i]**2*y for z, y in zip(f, h))+(C*(b[i]-b[j]),)
    return q, Fs

def instance(r, lo, k, delta=Q(1, 10**9)):
    n, fr = build(r, lo, k, delta); M = len(fr); FG = {}
    for i, j in combinations(range(M), 2):
        f, h = functionals(r, n, fr[i], fr[j]); FG[i, j] = f, h
        val = [dot(f, m[3]) for m in fr]; assert all(val[j] <= z <= val[i] for z in val)     # antipodal frames
        for m in (fr[i], fr[j]): assert all(dot(f, d) == 0 == dot(h, d) for d in m[4])
        assert all(dot(h, sub(fr[l][3], fr[j][3])) > 0 for l in range(M) if l != j and val[l] == val[j])
    if k == lo:                                                                              # no extra dimension needed
        q, Fs, N = [m[3] for m in fr], {e: tuple(f) for e, (f, _) in FG.items()}, n
    else:
        e = 3
        while True:
            q, Fs = strictify(r, n, fr, FG, Q(1, 10**e), Q(1, 10**e)); N = n+1
            if all(dot(H, q[j]) < dot(H, q[l]) < dot(H, q[i]) for (i, j), H in Fs.items() for l in range(M) if l not in (i, j)): break
            e += 3; assert e < 60
    Vs = [[tuple(d)+(0,)*(N-n) for d in m[4]] for m in fr]
    rho = Q(1)                                                                               # admissible size of the simplices
    for (i, j), H in Fs.items():
        z = [dot(H, x) for x in q]
        for l in range(M):
            if l in (i, j): assert all(dot(H, d) == 0 for d in Vs[l]); continue
            for d in Vs[l]:
                s = abs(dot(H, d))
                if s: rho = min(rho, min(z[l]-z[j], z[i]-z[l])/s)
        assert z[j] < z[i]
    rho /= 2; T = [[x]+[tuple(a+rho*b for a, b in zip(x, d)) for d in Vs[l]] for l, x in enumerate(q)]
    for (i, j), H in Fs.items():                                                             # the direct check at all vertices
        lo_, hi = dot(H, q[j]), dot(H, q[i])
        assert all(dot(H, x) == lo_ for x in T[j]) and all(dot(H, x) == hi for x in T[i])
        assert all(lo_ < dot(H, x) < hi for l in range(M) if l not in (i, j) for x in T[l])
    assert all(rank([sub(x, s_[0]) for x in s_[1:]]) == k for s_ in T)
    span = rank([sub(x, T[0][0]) for s_ in T for x in s_][1:])
    print("3. r=%d, a in [%d,%d]: %d strictly antipodal %d-simplices in R^%d (codim %d), all %d pairs, span %d" % (r, lo, k, M, k, N, N-k, M*(M-1)//2, span), flush=True)

instance(1, 0, 2); instance(1, 1, 2); instance(1, 1, 1); instance(2, 1, 1); instance(2, 0, 1)
if 'big' in sys.argv[1:]: instance(2, 1, 2)
print("OK: strict base data, counts S(12;0,21) > 2^49 and S(12;13,21) > 2^36, and the explicit strict instances are all verified exactly")
