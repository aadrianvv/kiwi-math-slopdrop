#!/usr/bin/env python3
"""Exact test of the gluing with trigonometric simplex placement (all product types m = 2..n together).
usage: full_glue.py n k copies nI seed        (d = kn, N = k(n+1) facets)
Written from the text of the argument only; no code shared with the earlier scripts.  Floats are used
only to propose data (node positions, LP multipliers); every reported fact is checked over Q (python-flint)."""
import sys, math, random
from flint import fmpq, fmpq_mat
import numpy as np
from scipy.optimize import linprog
Q = fmpq
def rat(x, q=10**7): return Q(round(x*q), q)
def fl(x): return int(x.p)/int(x.q)
def mat(rows): return fmpq_mat(len(rows), len(rows[0]), [Q(a) for r in rows for a in r])
def rows(M): return [[M[i,j] for j in range(M.ncols())] for i in range(M.nrows())]
def T(R): return [list(c) for c in zip(*R)]
def rk(R): return mat(R).rref()[1]
def dot(a, b): return sum((x*y for x, y in zip(a, b)), Q(0))
def solve(cols, v):              # unique solution of sum x_i cols_i = v (square system)
    return [r[0] for r in rows(mat(T(cols)).solve(mat([[a] for a in v])))]
def null(R):                     # basis of {x : R x = 0}
    E, r = mat(R).rref(); E = rows(E); nc = len(R[0]); piv = []
    for i in range(r): piv.append(next(j for j in range(nc) if E[i][j] != 0))
    out = []
    for f in range(nc):
        if f in piv: continue
        v = [Q(0)]*nc; v[f] = Q(1)
        for i, p in enumerate(piv): v[p] = -E[i][f]
        out.append(v)
    return out
def sgn(x): return 1 if x > 0 else (-1 if x < 0 else 0)

# ---------------------------------------------------------------- Lemma F
def placement(n, rng):
    """rational W_m (vertices in Q^D) and affine f_m = (const, linear) close to the Fejer data; verified exactly"""
    D = 2*(n-1); best = None
    for _ in range(4000):
        th = [0, 0] + [rng.random()*2*math.pi/m for m in range(2, n+1)]
        nodes = sorted((th[m]+2*math.pi*i/m) % (2*math.pi) for m in range(2, n+1) for i in range(m))
        gap = min([b-a for a, b in zip(nodes, nodes[1:])]+[nodes[0]+2*math.pi-nodes[-1]])
        if best is None or gap > best[0]: best = (gap, th)
    gap, th = best; W, f = {}, {}
    for m in range(2, n+1):
        t = [th[m]+2*math.pi*i/m for i in range(m)]
        W[m] = [[rat(g(j*s)) for j in range(1, n) for g in (math.cos, math.sin)] for s in t]
        F = [[Q(1, m)] + [rat(2/m*(1-j/m)*g(j*s)) if j < m else Q(0) for j in range(1, n) for g in (math.cos, math.sin)] for s in t]
        F[-1] = [Q(int(c == 0)) - sum((F[i][c] for i in range(m-1)), Q(0)) for c in range(D+1)]
        A = mat([[r[0]+dot(r[1:], p) for p in W[m]] for r in F])
        f[m] = rows(A.inv()*mat(F))
    marg = Q(1)
    for m in range(2, n+1):
        assert [sum(r[c] for r in f[m]) for c in range(D+1)] == [1]+[0]*D
        assert rk([r[1:] for r in f[m]]) == m-1
        for q in range(2, n+1):
            for l, p in enumerate(W[q]):
                v = [r[0]+dot(r[1:], p) for r in f[m]]
                if q == m: assert v == [int(i == l) for i in range(m)]
                else: marg = min(marg, min(v))
        marg = min(marg, min(r[0] for r in f[m]))          # f_m(0)
    assert marg > 0
    return D, W, f, marg, gap

# ---------------------------------------------------------------- targets
def sphere(n, rng, dim=None):
    dim = dim or n
    q = max(1, round(60*math.sqrt(max(dim-1, 1)/3)))      # scale so that |x|^2 has mean about 1 (no bias to a pole)
    x = [Q(rng.randint(-60, 60), q) for _ in range(dim-1)]; s = dot(x, x)
    p = [2*a/(1+s) for a in x] + [(s-1)/(1+s)]
    return p + [Q(0)]*(n-dim)
def shuffle_rot(n, rng):         # product of rational reflections, orthogonal
    R = rows(mat([[int(i == j) for j in range(n)] for i in range(n)]))
    for _ in range(2):
        v = [Q(rng.randint(-3, 3)) for _ in range(n)]
        if dot(v, v) == 0: continue
        vv = dot(v, v); R = [[a-2*dot(r, v)*b/vv for a, b in zip(r, v)] for r in R]
    return R
def circuit(m, n, rng):
    """m points on the unit sphere of Q^n, affinely independent, 0 in the relative interior of their hull"""
    if m == 2: P = [[Q(1)]+[Q(0)]*(n-1), [Q(-1)]+[Q(0)]*(n-1)]
    else:
        while True:
            P = [sphere(n, rng, m-1) for _ in range(m)]
            K = null(T([p[:m-1] for p in P]))
            if len(K) == 1 and (all(a > 0 for a in K[0]) or all(a < 0 for a in K[0])): break
    R = shuffle_rot(n, rng)
    return [[dot(p, c) for c in T(R)] for p in P]
def hat(u): return [Q(1)]+u

def make_target(n, k, m, rng):
    """U = N points on the unit sphere (so convex position = exactly N facets); chart (blocks, pivots, h), weights.
    m >= 2: chart of type II_m, all pivots outside M_+ ; m = 1: chart of type I (case 3: pivot b with alpha_b > 0)."""
    N = k*(n+1); e = [Q(1)]+[Q(0)]*n
    while True:
        mm = m if m > 1 else rng.randint(2, n+1)
        U = circuit(mm, n, rng); mp = len(U)
        while len(U) < N: U.append(sphere(n, rng))
        if len({tuple((a.p, a.q) for a in u) for u in U}) < N: continue
        B = list(range(n+1)); H = [hat(u) for u in U]
        if rk([H[i] for i in B]) < n+1: continue
        blocks = [list(range(j*(n+1), (j+1)*(n+1))) for j in range(1, k)]
        if any(rk([H[i] for i in b]) < n+1 for b in blocks): continue
        # 0 interior: strictly positive relation among all points
        al = solve([H[b] for b in B], e)
        lam = [None]*N; h = [0]*N; rho = []; ok = True; piv = []
        prev = [b for b in B if al[b] == 0] if m > 1 else [b for b in B if al[b] > 0]
        for b in blocks:
            w = rng.choice(prev); beta = solve([H[y] for y in b], H[w]); piv.append((b, w, beta)); prev = prev + (b if m > 1 else [])
        if m > 1:
            assert [b for b in B if al[b] != 0] == list(range(m)) and all(al[b] > 0 for b in range(m))
            for b in B: h[b] = sgn(al[b]); lam[b] = abs(al[b]) if al[b] != 0 else Q(1)
        else:
            b, w, beta = piv[0]
            y0 = max(range(n+1), key=lambda i: fl(beta[i])); kap = solve([H[c] for c in B], H[b[y0]]); Dq = Q(1)
            while abs(Dq*beta[y0]*kap[w]) > Q(1, 2): Dq /= 2
            assert min(beta) < 0
            aw = al[w]/(1-Dq*beta[y0]*kap[w]); a2 = [aw if c == w else al[c]+Dq*beta[y0]*aw*kap[c] for c in B]
            for c in B: h[c] = sgn(a2[c]); lam[c] = abs(a2[c]) if a2[c] != 0 else Q(1)
            h[b[y0]] = -Dq
        for b, w, beta in piv:
            r = [0]*N; r[w] = 1
            for y, bb in zip(b, beta): r[y] = -sgn(bb); lam[y] = abs(bb)*lam[w] if bb != 0 else Q(1)
            rho.append(r)
        for r in rho: assert all(sum((r[i]*lam[i]*H[i][c] for i in range(N)), Q(0)) == 0 for c in range(n+1))
        assert [sum((h[i]*lam[i]*H[i][c] for i in range(N)), Q(0)) for c in range(n+1)] == e
        assert min(lam) > 0
        # upper bound for lam_i (1 - u_i w) on Q_U : -u_i = sum mu_j u_j, mu >= 0  (exact, via an LP basis); proves boundedness
        bound = Q(0); Uf = np.array([[fl(a) for a in u] for u in U])
        for i in range(N):
            res = linprog(np.ones(N), A_eq=Uf.T, b_eq=-Uf[i], bounds=(0, None), method='highs-ds')
            if res.status != 0: ok = False; break
            J = [j for j in range(N) if res.x[j] > 1e-9]
            for j in range(N):
                if len(J) == n: break
                if j not in J and rk([U[a] for a in J+[j]]) == len(J)+1: J.append(j)
            mu = solve([U[j] for j in J], [-a for a in U[i]])
            if min(mu) < 0: ok = False; break
            bound = max(bound, lam[i]*(1+sum(mu)))
        if not ok: continue
        cp = Q(int(bound)+2)
        assert max(lam) < cp
        return dict(m=m, U=U, lam=lam, h=[Q(a) for a in h], rho=[[Q(a) for a in r] for r in rho], cp=cp, N=N)

# ---------------------------------------------------------------- gluing
def main(n, k, copies, nI, seed):
    rng = random.Random(seed); d = k*n; N = k*(n+1)
    D, W, f, marg, gap = placement(n, rng); assert d-D >= 2
    print(f"n={n} N={N} d={d} D={D} dim E0={d-D}: Lemma F data exact, min foreign value {fl(marg):.3g}, node gap {gap:.3g}")
    charts = [make_target(n, k, m, rng) for m in range(2, n+1) for _ in range(copies)] + [make_target(n, k, 1, rng) for _ in range(nI)]
    M = len(charts); cs = []
    for s in range(M):
        a = rat(math.tan(math.pi*(s+.5)/M-math.pi/2), 1000)
        cs.append([Q(0)]*D+[(1-a*a)/(1+a*a), 2*a/(1+a*a)]+[Q(0)]*(d-D-2))
    assert all(dot(c, c) == 1 for c in cs)
    cmax = [max(dot(cs[s], cs[t]) for t in range(M) if t != s) for s in range(M)]; assert max(cmax) < 1
    Lin = max(sum(abs(a) for a in r[1:]) for m in f for r in f[m])
    eps = min(marg/(2*Lin), (1-max(cmax))/2, Q(1, 2))
    if len(sys.argv) > 6: eps = Q(int(sys.argv[6]))                             # negative control: eps far too large
    for s, C in enumerate(charts):
        m, h, rho = C['m'], C['h'], C['rho']; c = cs[s]; idx = list(range(m)) if m > 1 else []
        # recession direction v (strictly positive on the F-coordinates) and base point p0 of F
        con = rho+[h]+[[Q(int(i == j)) for i in range(N)] for j in idx]
        K = null(con)                                                           # lin(aff F), dimension d-m+1
        assert len(K) == (d-m+1 if m > 1 else d)
        if m > 1: v = [Q(0) if i in idx else C['lam'][i] for i in range(N)]; p0 = [Q(0)]*N
        else:
            res = linprog(np.r_[np.zeros(N), -1], A_eq=np.array([[fl(a) for a in r]+[0] for r in rho+[h]]), b_eq=np.zeros(k),
                          A_ub=np.c_[-np.eye(N), np.ones(N)], b_ub=np.zeros(N), bounds=[(0, 1)]*(N+1))
            v = [Q(0)]*N
            G = mat(T(K)); GF = np.array([[fl(a) for a in r] for r in rows(G)])
            y = np.linalg.lstsq(GF, res.x[:N], rcond=None)[0]
            v = [a[0] for a in rows(G*mat([[rat(q)] for q in y]))]; p0 = C['lam']
        assert all(v[i] > 0 for i in range(N) if i not in idx) and all(dot(r, v) == 0 for r in con)
        basF = [v]
        for w in K:
            if len(basF) < len(K) and rk(basF+[w]) == len(basF)+1: basF.append(w)
        linf = [r[1:]+[Q(0)]*(d-D) for r in f[m]] if m > 1 else []
        perp = null(linf+[c]); assert len(perp) == len(K)-1                     # N_m cap c^perp
        C.update(v=v, p0=p0, basF=basF, perp=perp, idx=idx, linf=linf, mu=Q(1))
    def build(s):
        """Psi_s and its inverse as exact affine maps on extended coordinates; nu is set so that the block has |b|_1 <= eps"""
        C = charts[s]; m, idx, c = C['m'], C['idx'], cs[s]
        # coordinates (a, b_2..b_q) of a point of aff F are linear in z: left inverse
        # full affine basis of aff P_C :  z = sum_i delta_i e_i + p0 + a v + sum b_j w_j
        cols = [[Q(int(i == j)) for i in range(N)] for j in idx] + C['basF']
        q = len(C['basF']); X = mat(T(cols))
        extra = []; cur = [list(r) for r in cols]
        for j in range(N):
            if len(cur) == N: break
            u = [Q(int(i == j)) for i in range(N)]
            if rk(cur+[u]) == len(cur)+1: cur.append(u)
        inv = rows(mat(T(cur)).inv())[:len(cols)]                                # coordinates of z-p0 on aff P_C
        ar, br = inv[len(idx)], inv[len(idx)+1:]
        def width(r):                                                           # max |r.(z-p0)| over the box [0,c']^N
            o = dot(r, C['p0']); return max(abs(sum((min(a, Q(0)) for a in r), Q(0))*C['cp']-o), abs(sum((max(a, Q(0)) for a in r), Q(0))*C['cp']-o))
        size = C['mu']*width(ar)*sum(abs(a) for a in c)
        for r, p in zip(br, C['perp']): size += width(r)*sum(abs(a) for a in p)
        nu = eps/size
        # columns of Psi in R^d
        im = ([w+[Q(0)]*(d-D) for w in W[m]] if m > 1 else []) + [[-nu*C['mu']*a for a in c]] + [[nu*a for a in p] for p in C['perp']]
        lin = mat(T(im))*mat(inv)                                               # d x N
        off = [c[i]-dot(rows(lin)[i], C['p0']) for i in range(d)]
        # inverse: x -> z
        if m > 1:
            fm = [r+[Q(0)]*(d-D) for r in f[m]]                                 # (const, linear)
            A = mat([r[1:] for r in fm]+[]); Y = T(im[m:])                       # x - W f(x) - c in span(im[m:])
            WM = mat(T(im[:m])); I = mat([[int(i == j) for j in range(d)] for i in range(d)])
            res = I-WM*A; r0 = [-c[i]-dot(rows(WM)[i], [r[0] for r in fm]) for i in range(d)]
        else: Y = T(im); res = mat([[int(i == j) for j in range(d)] for i in range(d)]); r0 = [-a for a in c]
        ym = mat(Y); G = ym.transpose()*ym; L = G.inv()*ym.transpose()           # exact left inverse of Y
        assert L*ym == mat([[int(i == j) for j in range(q)] for i in range(q)])
        assert ym*(L*res) == res                                                 # x - W f(x) lies in N_m
        BF = mat(T(C['basF'])); Zl = BF*L*res; z0 = [p+q_[0] for p, q_ in zip(C['p0'], rows(BF*L*mat([[a] for a in r0])))]
        Zl = rows(Zl)
        if m > 1:
            for i, r in zip(idx, fm): Zl[i] = r[1:]; z0[i] = r[0]; 
        # round trip on aff P_C
        chk = mat(Zl)*lin; zz = [z0[i]+dot(Zl[i], off) for i in range(N)]
        pts = [C['lam']]+[[a+b for a, b in zip(C['lam'], w)] for w in null(C['rho']+[C['h']])]
        for p in pts: assert [zz[i]+dot(rows(chk)[i], p) for i in range(N)] == p
        assert lin.rank() >= d
        C.update(lin=lin, off=off, Zl=mat(Zl), z0=z0, nu=nu)
    def lower(C, r, r0):
        """exact lower bound of r.z + r0 on {0<=z<=c', rho z = 0, h z = 1} by weak LP duality"""
        eq = C['rho']+[C['h']]; best = None
        def val(y): return r0+y[-1]+C['cp']*sum((min(r[i]-sum((y[j]*eq[j][i] for j in range(k)), Q(0)), Q(0)) for i in range(N)), Q(0))
        b0 = val([Q(0)]*k)
        if b0 >= 0: return b0
        sc = max(abs(a) for a in r); rf = np.array([fl(a/sc) for a in r]); Ef = np.array([[fl(a) for a in e] for e in eq])
        cp = fl(C['cp'])
        res = linprog(rf, A_eq=Ef, b_eq=np.r_[np.zeros(k-1), 1], bounds=(0, cp), method='highs-ds')
        y = [rat(a, 10**12)*sc for a in res.eqlin.marginals]
        J = []; b1 = val(y)
        if b1 >= 0: return b1
        # exact multipliers from the optimal basis (needed when the minimum is exactly 0)
        order = sorted(range(N), key=lambda i: -min(res.x[i], cp-res.x[i]))
        for i in order:
            col = [e[i] for e in eq]
            if rk([[e[a] for e in eq] for a in J]+[col]) == len(J)+1: J.append(i)
            if len(J) == k: break
        y = [a[0] for a in rows(mat([[e[i] for e in eq] for i in J]).solve(mat([[r[i]] for i in J])))]
        return max(b1, val(y))
    for s in range(M): build(s)
    dirty = set(range(M)); rounds = 0; tight = 0
    minv = {}
    while dirty:
        rounds += 1; bad = set(); assert rounds < 200
        for s in range(M):
            for t in range(M):
                if s == t or (s not in dirty and t not in dirty): continue
                S, C = charts[s], charts[t]
                PL = rows(S['Zl']*C['lin']); po = [S['z0'][i]+dot(rows(S['Zl'])[i], C['off']) for i in range(N)]
                for i in range(N):
                    lb = lower(C, PL[i], po[i]); minv[s, t, i] = lb
                    if lb < 0:
                        if i in S['idx']: raise SystemExit(f"FAIL: simplex inequality {i} of chart {s} (II_{S['m']}) on block {t} (type {C['m']}): {lb}")
                        bad.add(s)
        for s in bad: charts[s]['mu'] /= 8; build(s)
        dirty = bad
    simp = [(s, t, i) for (s, t, i) in minv if i in charts[s]['idx']]
    eqz = sum(1 for a in simp if minv[a] == 0); pos = sum(1 for a in simp if minv[a] > 0)
    print(f"{M} blocks, types " + " ".join('I' if C['m'] == 1 else f"II_{C['m']}" for C in charts))
    print(f"all {len(minv)} cross inequalities hold exactly (rounds {rounds}); simplex ineqs: {pos} strictly positive bounds, {eqz} tight; min mu 8^{min(math.log(fl(C['mu']),8) for C in charts):.0f}, eps {fl(eps):.2g}")
    # sections: Phi_s(w) = Psi_s(lam_i(1-u_i.w)); Phi(0) interior, Phi injective, inequalities of chart s pull back to those of Q_U
    for s, C in enumerate(charts):
        lamU = mat([[C['lam'][i]]+[-C['lam'][i]*a for a in C['U'][i]] for i in range(N)])
        Phi = C['lin']*lamU; Ph = rows(Phi)
        for i in range(d): Ph[i][0] += C['off'][i]
        assert rk([r[1:] for r in Ph]) == n
        back = rows(C['Zl']*mat(Ph))
        for i in range(N): back[i][0] += C['z0'][i]
        assert back == rows(lamU)
        assert all(0 < a < C['cp'] for a in C['lam'])
    print(f"all {M} targets ({n}-polytopes with exactly {N} facets) are proper sections of the one {d}-polytope  OK")
main(*map(int, sys.argv[1:6]))
