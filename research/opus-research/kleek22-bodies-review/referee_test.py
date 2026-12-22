#!/usr/bin/env python3
"""Referee's own tests for kleek22-bodies (tests, not proofs).  usage: referee_test.py lemma3|rank|glue|all
lemma3  exact rank of the forms q_r for adversarial facet normals, random positive weights, adversarial partitions into 6 blocks
rank    exact rank of the derivative (similar embedding R^3 -> R^d) -> (N facet planes), polyhedron with N facets
glue    a finite convex hull K in R^d glued from several charts; the sections of K are recomputed from K alone by linear programming"""
import sys, random
from fractions import Fraction as Fr
import numpy as np
from flint import fmpq_mat, fmpq
from scipy.optimize import least_squares, linprog
from scipy.spatial import ConvexHull
random.seed(1); np.random.seed(1)
def rk(rows): return fmpq_mat(len(rows), len(rows[0]), [fmpq(x.numerator, x.denominator) for r in rows for x in map(Fr, r)]).rank()
def rat(t):                                   # rational point of the unit circle
    t = Fr(t); return ((1-t*t)/(1+t*t), 2*t/(1+t*t))
def ring(k):                                  # k rational points on the circle, 0 inside their hull
    return [rat(Fr(round(1000*np.tan(np.pi*(i+.37)/k)), 1000)) for i in range(k)]
def configs():                                # polar tuples u: vertices of a 3-polytope with 0 inside
    C = {}
    e = [(1,0,0),(0,1,0),(0,0,1)]; neg = lambda v: tuple(-x for x in v)
    C['cube'] = e+[neg(v) for v in e]
    C['parallelepiped'] = [(1,0,0),(1,2,0),(1,1,3)]+[neg(v) for v in [(1,0,0),(1,2,0),(1,1,3)]]
    C['box, unequal'] = [(1,0,0),(-5,0,0),(0,1,0),(0,-Fr(1,7),0),(0,0,1),(0,0,-9)]
    for k in (4,5,6,7,10,16):
        R = ring(k)
        C[f'prism{k}'] = [(x,y,0) for x,y in R]+[(0,0,1),(0,0,-2)]
        C[f'pyramid{k+1}'] = [(x,y,-Fr(1,3)) for x,y in R+[ (Fr(3,5),Fr(4,5)) ] if (x,y) != (Fr(3,5),Fr(4,5))][:k]+[(Fr(3,5),Fr(4,5),-Fr(1,3)),(0,0,1)]
        C[f'dual of bipyramid-like, skew{k}'] = [(x,y,0) for x,y in R]+[(Fr(1,9),0,1),(0,Fr(1,8),-1)]
    for m in (3,4,5,8):                       # centrally symmetric: all facets in parallel pairs
        V = [(x,y,Fr(1,2)) for x,y in ring(2*m)[:m]]+[(0,0,1)]; V += [neg(v) for v in V]
        C[f'zonotope-like, {m+1} parallel pairs'] = V
    C['antiprism 4+4'] = [(1,0,1),(0,1,1),(-1,0,1),(0,-1,1),(1,1,-1),(-1,1,-1),(-1,-1,-1),(1,-1,-1)]
    C['octahedron (8 facets)'] = [(a,b,c) for a in (1,-1) for b in (1,-1) for c in (1,-1)]
    C['cuboctahedral, 14'] = C['octahedron (8 facets)']+[tuple(Fr(3,2)*x for x in v) for v in C['cube']]
    C['rhombic dodecahedron'] = [p for a in (1,-1) for b in (1,-1) for p in ((a,b,0),(a,0,b),(0,a,b))]
    for N in (7,9,12):                        # points on the moment curve, moved so that 0 is inside
        P = [(Fr(t),Fr(t*t),Fr(t**3)) for t in range(-(N//2), N-N//2)]; c = [sum(p[k] for p in P)/N for k in range(3)]
        C[f'cyclic{N}'] = [tuple(p[k]-c[k] for k in range(3)) for p in P]
    for N in (6,7,8,9,13):                    # all polar points on two rational circles through a common pair
        R = ring(N-2); C[f'two planes{N}'] = [(x,0,y) if i % 2 else (0,x,y) for i,(x,y) in enumerate(R)]+[(0,0,Fr(11,10)),(0,0,-Fr(11,10))]
    out = {}
    for n, U in C.items():
        U = [tuple(map(Fr, u)) for u in U]
        if len(set(U)) != len(U): continue
        H = ConvexHull(np.array(U, float))
        if len(H.vertices) == len(U) and H.equations[:, 3].max() < -1e-9: out[n] = U
        else: print('   skipped (not a valid tuple):', n)
    return out
def lemma3():
    tot = 0; bad = []
    for name, U in configs().items():
        N = len(U); worst = 6; cnt = 0
        for rep in range(40):
            a = [[Fr(random.randint(1, 30), random.randint(1, 9) if rep % 2 else 1)*x for x in u] for u in U]
            idx = list(range(N))
            if rep == 0: a = [list(u) for u in U]
            if rep % 4 == 1: random.shuffle(idx)
            if rep % 4 == 2: idx = [i for i in idx if U[i][2] == 0]+[i for i in idx if U[i][2] != 0]
            if rep % 4 == 3: idx = [i for i in idx if U[i][2] != 0]+[i for i in idx if U[i][2] == 0]
            s = sorted(random.sample(range(1, N), 5)); s = [0]+s+[N]
            if rep % 8 == 2: s = [0,1,2,3,4,5,N]
            if rep % 8 == 6: s = [0]+list(range(N-5, N+1))
            blocks = [idx[s[j]:s[j+1]] for j in range(6)]
            A = fmpq_mat(N, 3, [fmpq(x.numerator, x.denominator) for r in a for x in r])
            T1 = fmpq_mat(N, 3, [fmpq(random.randint(-99, 99)) for _ in range(3*N)]); I3 = fmpq_mat(3, 3, [1,0,0,0,1,0,0,0,1])
            At = A.transpose(); T = T1-A*(At*A).inv()*(At*T1-I3); assert At*T == I3
            M = [[sum(((A[i,p]*T[i,q]+A[i,q]*T[i,p]) for i in B), fmpq(0)) for p in range(3) for q in range(p, 3)] for B in blocks]
            r = fmpq_mat(6, 6, [x for row in M for x in row]).rank(); worst = min(worst, r); cnt += 1
        tot += cnt
        if worst < 6: bad.append(name)
        print(f"  {name:32s} N={N:2d}  min rank over {cnt} weights/partitions: {worst}")
    print(f"lemma3: {tot} exact ranks, configurations with rank < 6: {bad}")
def deriv_rank(U, d, tries=3):
    """phi(w) = (w,0) in R^d, half-spaces a_i.x <= l_i, a_i = (l_i u_i, v_i).  Tangent: p', B' = [c I + skew ; X]."""
    N = len(U); best = 0
    for _ in range(tries):
        l = [Fr(random.randint(1, 20)) for _ in range(N)]
        a = [[l[i]*x for x in U[i]]+[Fr(random.randint(-50, 50)) for _ in range(d-3)] for i in range(N)]
        rows = []
        for k in range(d): rows.append([a[i][k]*U[i][m]/l[i] for i in range(N) for m in range(3)])          # p' = e_k
        Bs = [[(m, m, 1) for m in range(3)]]+[[(p, q, 1), (q, p, -1)] for p, q in ((0,1),(0,2),(1,2))]+[[(k, m, 1)] for k in range(3, d) for m in range(3)]
        for B in Bs:
            row = [Fr(0)]*(3*N)
            for k, m, s in B:
                for i in range(N): row[3*i+m] += s*a[i][k]/l[i]
            rows.append(row)
        assert len(rows) == 4*d-5
        best = max(best, rk(rows))
    return best
def rank():
    T = {'regular': [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)], 'corner': [(-1,0,0),(0,-1,0),(0,0,-1),(1,1,1)],
         'sliver': [(1000,0,1),(-1000,0,1),(0,1000,-1),(0,-1000,-1)], 'needle': [(1000,0,1),(-500,800,1),(-500,-801,1),(0,0,-1)],
         'cap': [(1,0,1000),(-1,1,1000),(-1,-1,1000),(0,0,-1)], 'one tiny facet': [(1,0,0),(-1,Fr(1,999),0),(-1,-Fr(1,999),1),(-1,0,-1)]}
    for n, U in T.items():
        U = [tuple(map(Fr, u)) for u in U]
        print(f"  tetrahedron {n:15s} d=5: rank {deriv_rank(U, 5)} (need 12, parameters 15);  d=4: rank {deriv_rank(U, 4)} (parameters 11)")
    P5 = {'tri. prism': [(1,0,0),(-1,1,0),(-1,-1,0),(0,0,1),(0,0,-1)], 'pyramid': [(1,0,-1),(0,1,-1),(-1,0,-1),(0,-1,-1),(0,0,1)], 'generic': [(3,1,-1),(-1,3,-2),(-2,-3,-1),(1,-2,3),(0,1,4)]}
    for n, U in P5.items(): print(f"  N=5 {n:11s} d=5: rank {deriv_rank(U, 5)} (need 15, parameters 15);  d=6: rank {deriv_rank(U, 6)}")
    for n, U in configs().items():
        N = len(U); d = -(-(3*N+5)//4)
        if N <= 13: print(f"  {n:32s} N={N:2d} d={d}: rank {deriv_rank(U, d)} of {3*N}, parameters {4*d-5}")
# ---------------------------------------------------------------- gluing
def verts(U):
    H = ConvexHull(U); return np.array(sorted({tuple(np.round(-e[:3]/e[3], 12)) for e in H.equations}))
def chart(U0, d, th):
    """half-spaces a_i.x <= l_i with a_i = (l_i u_i, -z_i/sqrt(th), ell_i), base embedding w -> (w,0); returns solver"""
    N = len(U0); D = np.ones(d); D[3] = th                                 # metric; coordinate 3 is rescaled by sqrt(th)
    best = None
    for _ in range(60):
        l = np.random.uniform(.5, 1.5, N); z = np.random.uniform(.4, 1.6, N); ell = np.random.normal(size=(N, d-4))*.8
        a = np.c_[l[:, None]*U0, -z, ell]
        def unp(x): return x[:d], x[d:4*d].reshape(d, 3)
        def F(x, U):
            p, B = unp(x); G = B.T@(D[:, None]*B)
            return np.r_[((a@B)-(l-a@p)[:, None]*U).ravel(), G[0,1], G[0,2], G[1,2], G[0,0]-G[1,1], G[0,0]-G[2,2]]
        x0 = np.r_[np.zeros(d), np.eye(d, 3).ravel()]
        J = np.array([(F(x0+1e-6*e, U0)-F(x0-1e-6*e, U0))/2e-6 for e in np.eye(4*d)]); s = np.linalg.svd(J)[1]; s = s[3*N+4]
        if best is None or s > best[0]: best = (s, a, l, F, x0, unp)
    s, a, l, F, x0, unp = best; S = np.sqrt(D)
    def solve(U):
        r = least_squares(F, x0, args=(U,), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        p, B = unp(r.x); ok = np.abs(r.fun).max() < 1e-11 and (l-a@p).min() > 0
        return ok, S*p, S[:, None]*B
    A = a/S; nr = np.linalg.norm(A, axis=1); return A/nr[:, None], l/nr, solve
def rot(f, p):                                                             # orthogonal map with f -> p
    v = f-p; return np.eye(len(f))-2*np.outer(v, v)/(v@v) if v@v > 1e-20 else np.eye(len(f))
def shapes(N):
    if N == 4: return [np.array(x, float) for x in ([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)], [(-1,0,0),(0,-1,0),(0,0,-1),(1,1,1)], [(1,0,.3),(-1,0,.3),(0,1,-.3),(0,-1,-.3)],
        [(1,0,.2),(-.5,.8,.2),(-.5,-.8,.2),(0,0,-.3)], [(.3,0,1),(-.2,.3,1),(-.2,-.3,1),(0,0,-1)], [(2,.1,0),(-2,.1,.1),(0,-1,1),(0,-1,-1.1)])]
    L = []
    t = 2*np.pi*np.arange(N-2)/(N-2); L.append(np.r_[np.c_[np.cos(t), np.sin(t), 0*t], [(0,0,1),(0,0,-1)]])               # prism (cube for N = 6)
    t = 2*np.pi*np.arange(N-1)/(N-1); L.append(np.r_[np.c_[np.cos(t), np.sin(t), 0*t-.4], [(0,0,1)]])                      # pyramid
    while len(L) < 4:
        v = np.random.normal(size=(N, 3)); v /= np.linalg.norm(v, axis=1)[:, None]
        if ConvexHull(v).equations[:, 3].max() < -.25: L.append(v)
    return L
def glue(N, d, eps, per):
    S = shapes(N); M = len(S); P = np.random.normal(size=(4000, d)); P /= np.linalg.norm(P, axis=1)[:, None]; pts = [P[0]]
    while len(pts) < M: pts.append(max(P, key=lambda x: min(np.linalg.norm(x-y) for y in pts)))
    f = -np.eye(d)[3]; Ds = [min(np.linalg.norm(p-q) for q in pts if q is not p) for p in pts]
    pieces = []; flats = []; info = []; cones = []; own = []; fail = 0
    for s in range(M):
        th = 1e-2
        while True:
            A, b, solve = chart(S[s], d, th); dev = np.linalg.norm(A-f, axis=1).max()
            if dev <= Ds[s]**2/8: break
            th /= 4
        sec = []
        for k in range(per):
            U = S[s]+eps*np.random.uniform(-1, 1, S[s].shape)*(k > 0); ok, p, B = solve(U)
            if not ok: fail += 1; continue
            sec.append((U, p, B, verts(U)@B.T+p))
        rad = max(np.linalg.norm(x[3], axis=1).max() for x in sec); rho = Ds[s]**2/8/rad*.99; O = rot(f, pts[s])
        for U, p, B, V in sec: pieces.append(pts[s]+rho*V@O.T); flats.append((U, pts[s]+rho*O@p, rho*O@B))
        cones.append((s, A@O.T, A@O.T@pts[s]+rho*b)); own.append(len(flats))
        info.append((th, dev, Ds[s]**2/8))
    K = np.concatenate(pieces); err = 0; iso = 0; lp = 0; nofail = {}
    c0 = K.mean(0); start = [0]+own; cnt = np.cumsum([0]+[len(x) for x in pieces]); margin = np.inf; inside = -np.inf
    for s, A, b in cones:                                 # K in T_s(Pi_s): all points of the other pieces strictly inside, own points inside
        lo, hi = cnt[start[s]], cnt[start[s+1]]; v = K@A.T-b; oth = np.r_[v[:lo], v[hi:]]
        margin = min(margin, -oth.max()); inside = max(inside, v[lo:hi].max())
    for U, p, B in flats:
        G = B.T@B; iso = max(iso, np.abs(G/np.trace(G)*3-np.eye(3)).max())
        W = np.r_[U/np.linalg.norm(U, axis=1)[:, None]**2, np.random.normal(size=(6, 3))]   # facet directions and random ones
        for w in W:                                       # largest t with phi(t w) in K = conv(points), computed from the points only
            sc = np.linalg.norm(B@w)
            X = (K-p)/sc; g = 1/np.maximum(1, np.linalg.norm(X, axis=1))                     # column scaling
            for meth in ('highs-ds', 'highs-ipm'):
                r = linprog(np.r_[np.zeros(len(K)), -1], A_eq=np.r_[np.c_[(X*g[:, None]).T, -B@w/sc], [np.r_[g, 0]]], b_eq=np.r_[np.zeros(d), 1], method=meth,
                            options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
                if r.status == 0: break
                nofail[meth] = nofail.get(meth, 0)+1
            true = 1/(U@w).max(); err = max(err, abs(-r.fun/true-1) if r.status == 0 else np.inf); lp += 1
    print(f"  N={N} d={d}: {M} charts, {len(flats)} target polytopes (unsolved {fail}), K = hull of {len(K)} points, affine dim {np.linalg.matrix_rank(K-c0, 1e-9)};"
          f"\n     {lp} linear programs, max relative error of the section of K: {err:.1e}; deviation from similarity {iso:.1e}; solver failures {nofail};"
          f"\n     other charts' points inside each polyhedron with margin {margin:.2f}, own points: max violation {inside:.0e}; theta {min(i[0] for i in info):.1e}..{max(i[0] for i in info):.1e}")
w = sys.argv[1] if len(sys.argv) > 1 else 'all'
if w in ('lemma3', 'all'): lemma3()
if w in ('rank', 'all'): print('rank'); rank()
if w in ('glue', 'all'):
    print('glue'); glue(4, 5, .05, 15); glue(5, 6, .02, 8); glue(6, 6, .003, 8); glue(9, 8, .0005, 4)
