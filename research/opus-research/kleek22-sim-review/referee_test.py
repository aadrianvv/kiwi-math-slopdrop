#!/usr/bin/env python3
"""Independent referee tests for kleek22-sim (tests, not proofs).  Usage: referee_test.py [plane|lower3|lower4|body|glue|all]
plane : builds the plane in R^{N+1}, then RECOMPUTES the section of the full polytope P_N (all 2(N+1) inequalities, vertex enumeration)
        and compares its sides and angles with the target, by 400-digit arithmetic. N=3..8; special and random thin polygons.
lower3: largest angle of a triangular section of random 3-polytopes, by optimisation (Shephard mechanism).
lower4: pentagons in random 4-polytopes. For each ordered facet 5-tuple the similar copies are the solutions of a 10x12 linear system and 2 conics;
        ALL real solutions are found. Reports whether the squashed pentagon Q^eps is a section, for eps -> 0.
body  : N=3,4,5,6: Newton solution of the chart equation for perturbed polygons, for T = 1, 1e2, 1e4, 1e6 with the same perturbation size.
glue  : n=3, N=5 (d=6): all sign types glued on the sphere; LP check that K is inside every cone; sections congruent to random 3-polytopes with 5 facets.
"""
import sys, math, random, itertools
import numpy as np
from mpmath import mp, mpf
mp.dps = 400
rng = np.random.default_rng(7); random.seed(7)

def cross(a, b): return a[0]*b[1]-a[1]*b[0]
def sub(a, b): return (a[0]-b[0], a[1]-b[1])
def ln(a): return mp.sqrt(a[0]**2+a[1]**2)

def convex(V):
    n = len(V); return all(cross(sub(V[(i+1)%n], V[i]), sub(V[(i+2)%n], V[(i+1)%n])) > 0 for i in range(n))

def targets(N):
    e = mpf(10)**-25; out = []
    P = lambda *a: [(mpf(x), mpf(y)) for x, y in a]
    if N == 3: out += [P((0,0),(1,0),(0.5,e)), P((0,0),(1,0),(-1,e)), P((0,0),(1,0),(-1/e,1)), P((0,0),(1,0),(0,1)), P((0,0),(1,0),(1-e,e*e)), P((0,0),(e,0),(0,1))]
    if N == 4: out += [P((0,0),(1,0),(1,1),(0,1)), P((0,0),(1,0),(1+3*e,e),(3*e,e)), P((0,0),(1,0),(1-e,e),(e,e)), P((0,0),(1,0),(e,1),(0,1)),
                       P((0,0),(1,0),(mpf(1)/2+e,mpf(1)/2),(0,1)), P((0,0),(1,0),(5,1),(4,1)), P((0,0),(1,0),(1,e),(0,1)), P((0,-e),(1,0),(0,1),(-1/e,0))]
    if N in (6, 8):
        h = N//2; out.append([(mp.cos(mp.pi*i/h), e*mp.sin(mp.pi*i/h)) for i in range(N)])
    out.append([(mp.cos(2*mp.pi*i/N), mp.sin(2*mp.pi*i/N)) for i in range(N)])
    for _ in range(60):      # random: points of an ellipse with clustered angles, very flat
        while True:
            a = sorted({mpf(random.choice([0,1,2,4]))+mpf(random.random())*mpf(10)**random.choice([0,0,-3,-10]) for _ in range(N)})
            q = mpf(10)**random.choice([0,-1,-5,-20]); s = random.uniform(-3, 3)
            V = [(mp.cos(t)+s*q*mp.sin(t), q*mp.sin(t)) for t in a]
            if len(V) == N and convex(V): break
        out.append(V)
    for V in out: assert convex(V), (N, V)
    return out

def plane_test(N, V0):
    sh = random.randrange(N); V = V0[sh:]+V0[:sh]
    c = (sum(v[0] for v in V)/N, sum(v[1] for v in V)/N); V = [sub(v, c) for v in V]
    D = max(ln(sub(a, b)) for a in V for b in V); V = [(x*mpf(9)/10/D, y*mpf(9)/10/D) for x, y in V]
    u = []
    for i in range(N):
        a, b = V[i], V[(i+1)%N]; d = cross(a, b); u.append(((b[1]-a[1])/d, (a[0]-b[0])/d))
    k = (N-1)//3; lam = [mpf(1)]*N
    det3 = lambda p, q, r: cross(sub(q, p), sub(r, p))
    for j in range(k):
        i = [0, 3*j+1, 3*j+2, 3*j+3]
        # affine dependence from signed areas
        co = [det3(*[u[i[m]] for m in range(4) if m != s])*(-1)**s for s in range(4)]
        co = [x/co[0] for x in co]; assert co[1] < 0 < co[2] and co[3] < 0
        for s in (1, 2, 3): lam[i[s]] = abs(co[s])
    A = [(-lam[i]*u[i][0], -lam[i]*u[i][1]) for i in range(N)]
    s11, s12, s22 = sum(a[0]**2 for a in A), sum(a[0]*a[1] for a in A), sum(a[1]**2 for a in A)
    L = (s11+s22)/2+mp.sqrt(((s11-s22)/2)**2+s12**2); m = 1/L
    r11, r12, r22 = 1-m*s11, -m*s12, 1-m*s22
    if max(abs(r11), abs(r22)) < mpf(10)**-350: b = (mpf(0), mpf(0))
    elif r11 > r22: b = (mp.sqrt(r11), r12/mp.sqrt(r11))
    else: b = (r12/mp.sqrt(r22), mp.sqrt(r22))
    lin = [(mp.sqrt(m)*a[0], mp.sqrt(m)*a[1]) for a in A]+[b]
    tv = [b[0]*x+b[1]*y for x, y in V]
    con = [mp.sqrt(m)*x for x in lam]+[(1-max(tv)-min(tv))/2]        # values at the centroid; t centred on Q
    # --- from here on only (con, lin) are used: a plane in R^{N+1}
    eps = mpf(10)**-300
    for j in range(k):
        for g in (lambda i: con[i], lambda i: lin[i][0], lambda i: lin[i][1]):
            assert abs(g(0)-g(3*j+1)+g(3*j+2)-g(3*j+3)) < eps
    G = [sum(l[p]*l[q] for l in lin) for p, q in ((0,0),(0,1),(1,1))]
    assert abs(G[0]-1) < eps and abs(G[1]) < eps and abs(G[2]-1) < eps, 'not isometric'
    ineq = [(con[i], lin[i]) for i in range(N+1)]+[(1-con[i], (-lin[i][0], -lin[i][1])) for i in range(N+1)]
    assert all(x[0] > 0 for x in ineq)                   # interior point: proper section
    W = [(mpf(-9), mpf(-9)), (mpf(9), mpf(-9)), (mpf(9), mpf(9)), (mpf(-9), mpf(9))]   # clip a big square
    for h, l in ineq:
        f = [h+l[0]*x+l[1]*y for x, y in W]; X = []
        for i in range(len(W)):
            j = (i+1) % len(W)
            if f[i] >= -eps: X.append(W[i])
            if (f[i] > eps and f[j] < -eps) or (f[i] < -eps and f[j] > eps):
                t = f[i]/(f[i]-f[j]); X.append((W[i][0]+t*(W[j][0]-W[i][0]), W[i][1]+t*(W[j][1]-W[i][1])))
        W = X
    U = [W[0]]
    for w in W[1:]:
        if ln(sub(w, U[-1])) > mpf(10)**-150 and ln(sub(w, U[0])) > mpf(10)**-150: U.append(w)
    assert len(U) == N, (N, len(U))
    err = min(max(ln(sub(U[(i+s)%N], V[i])) for i in range(N)) for s in range(N))
    side = min(ln(sub(V[i], V[i-1])) for i in range(N))
    return err/side

def t_plane():
    for N in range(3, 9):
        T = targets(N); w = max(plane_test(N, V) for V in T)
        print(f'plane N={N}: {len(T)} polygons, dim P_N = {N+1-(N-1)//3}; max vertex error / shortest side = {mp.nstr(w,3)}', flush=True)

def t_lower3():
    from scipy.optimize import minimize
    from scipy.spatial import ConvexHull
    for m in (4, 5, 6, 8):
        while True:              # bounded P only: 0 in the interior of the hull of the normals
            a = rng.normal(size=(m, 3)); a /= np.linalg.norm(a, axis=1)[:, None]
            if (ConvexHull(a).equations[:, -1] < -.1).all(): break
        best = 0
        def ang(x):
            U, _ = np.linalg.qr(x[3:9].reshape(3, 2)); p = x[:3]; g = a@U; c = 1-a@p
            if c.min() <= 0: return 0
            q = g/c[:, None]                # polar points; section is a triangle iff the hull of q is
            try: h = ConvexHull(q)
            except Exception: return 0
            if len(h.vertices) != 3: return 0
            n = q[h.vertices]; n = n/np.linalg.norm(n, axis=1)[:, None]
            if np.linalg.matrix_rank(n) < 2: return 0
            return max(math.pi-math.acos(np.clip(n[i]@n[j], -1, 1)) for i in range(3) for j in range(i))
        cand = []
        for _ in range(6000):
            x = np.concatenate([rng.normal(size=3)*rng.uniform(0, 1.6), rng.normal(size=6)]); v = ang(x)
            if v: cand.append((v, tuple(x)))
        cand.sort(reverse=True)
        for v, x in cand[:12]:
            r = minimize(lambda y: -ang(y), x, method='Nelder-Mead', options=dict(maxiter=1500)); best = max(best, -r.fun)
        print(f'lower3 m={m}: {len(cand)} triangular sections, largest angle found {math.degrees(best):.2f} deg', flush=True)

def conic2(p, q):   # real common zeros of two quadratics in (s,t); coefficients of 1,s,t,ss,st,tt; via resultant in s
    P = lambda c: [np.array([c[3]]), np.array([c[4], c[1]]), np.array([c[5], c[2], c[0]])]   # polys in t for s^2, s, 1
    A, B = P(p), P(q); M = np.polymul; S = np.polysub
    x = S(M(A[0], B[2]), M(A[2], B[0])); R = S(M(x, x), M(S(M(A[0], B[1]), M(A[1], B[0])), S(M(A[1], B[2]), M(A[2], B[1]))))
    out = []
    for t in np.roots(R):
        if abs(t.imag) > 1e-6*(1+abs(t)): continue
        t = t.real
        y0 = S(M(A[0], B[1]), M(A[1], B[0])); d = np.polyval(y0, t)
        if abs(d) < 1e-14: continue
        out.append((-np.polyval(x, t)/d, t))
    return out

def t_lower4():
    th = np.array([0.2, 1.3, 2.7, 3.9, 5.2]); u0 = np.c_[np.cos(th), np.sin(th)]*np.array([1, 1.1, .9, 1.05, .95])[:, None]
    m = 8
    for trial in range(3):
        while True:
            a = rng.normal(size=(m, 4)); a /= np.linalg.norm(a, axis=1)[:, None]
            from scipy.spatial import ConvexHull
            h = ConvexHull(a)
            if len(h.vertices) == m and (h.equations[:, -1] < -.05).all(): break
        row = []
        for eps in (1, .3, .1, .03, .01, .001):
            u = u0/np.array([1, eps])          # Q^eps = {(x, eps y)}
            Vq = np.array([np.linalg.solve(u[[i, (i+1) % 5]], [1, 1]) for i in range(5)])
            sol = good = 0
            for J in itertools.permutations(range(m), 5):
                # a_j.X_k + (a_j.p) u_ik = u_ik ; unknown p (4), X_1, X_2 (4+4)
                aj = a[list(J)]; Mx = np.zeros((10, 12))
                for g in (0, 1):
                    Mx[5*g:5*g+5, :4] = aj*u[:, g:g+1]; Mx[5*g:5*g+5, 4+4*g:8+4*g] = aj
                rhs = np.r_[u[:, 0], u[:, 1]]; sc = np.r_[np.ones(5), np.full(5, eps)]; Mx *= sc[:, None]; rhs = rhs*sc
                U, s, Vt = np.linalg.svd(Mx)
                if s[-1] < 1e-11: continue
                x0 = Vt[:10].T@((U.T@rhs)/s); K = Vt[10:]
                X = [x0]+[K[0], K[1]]; f = lambda B: [X[0]@B@X[0], 2*X[0]@B@X[1], 2*X[0]@B@X[2], X[1]@B@X[1], 2*X[1]@B@X[2], X[2]@B@X[2]]
                B1 = np.zeros((12, 12)); B1[4:8, 4:8] = np.eye(4); B1[8:, 8:] = -np.eye(4)
                B2 = np.zeros((12, 12)); B2[4:8, 8:] = np.eye(4)/2; B2 = B2+B2.T
                for sv, t in conic2(f(B1), f(B2)):
                    z = x0+sv*K[0]+t*K[1]; p = z[:4]; Y = z[4:].reshape(2, 4); mu = np.linalg.norm(Y[0])
                    if mu < 1e-9 or abs(Y[0]@Y[1]) > 1e-5*mu**2 or abs(np.linalg.norm(Y[1])-mu) > 1e-5*mu: continue
                    if (1-aj@p).min() < 1e-9: continue
                    sol += 1
                    if (a@(p[:, None]+Y.T@Vq.T)).max() < 1+1e-6: good += 1
            row.append(f'{eps}:{sol}/{good}')
        print(f'lower4 polytope {trial} ({m} facets in R^4): eps:conformal copies with the 5 facets/true sections  ', '  '.join(row), flush=True)

def t_body():
    from scipy.optimize import least_squares
    for N in (3, 4, 5, 6):
        m = -((-(2*N-4))//3); worst = {}
        for rep in range(8):
            th = np.sort(rng.uniform(0, 2*np.pi, N))
            while max(np.diff(np.r_[th, th[0]+2*np.pi])) > 2.6 or min(np.diff(np.r_[th, th[0]+2*np.pi])) < .4: th = np.sort(rng.uniform(0, 2*np.pi, N))
            u = np.c_[np.cos(th), np.sin(th)]; v = rng.uniform(-1, 1, (N, m)); v[:, 0] = rng.uniform(.2, 1, N)
            def F(x, T):
                B = x[:2*m].reshape(m, 2); c = x[2*m:3*m]; al = 1+x[3*m]+1j*x[3*m+1]; be = x[3*m+2:3*m+4]
                w = (u+v@B)/(1-v@c)[:, None]; Dl = np.r_[1/T**2, np.ones(m-1)]; G = np.eye(2)+B.T@(Dl[:, None]*B)
                e, E = np.linalg.eigh(G); H = E@np.diag(e**.5)@E.T; R = np.array([[al.real, -al.imag], [al.imag, al.real]])@H
                w = w@np.linalg.inv(R); return w/(1+w@be)[:, None]
            tgt = u+1e-3*rng.normal(size=u.shape)
            for T in (1, 1e2, 1e4, 1e6):
                r = least_squares(lambda x: (F(x, T)-tgt).ravel(), np.zeros(3*m+4), xtol=1e-15, ftol=1e-15, gtol=1e-15)
                q = worst.setdefault(T, [0, 0]); q[0] = max(q[0], np.abs(r.fun).max()); q[1] = max(q[1], np.abs(r.x).max())
        print(f'body N={N}, d={m+2}: '+'; '.join(f'T={T:g}: residual {q[0]:.1e}, |param| {q[1]:.2f}' for T, q in worst.items()), flush=True)

def t_glue():
    from scipy.optimize import linprog
    from scipy.spatial import HalfspaceIntersection
    n, N, d = 3, 5, 6
    types = []
    for e in itertools.product((-1, 0, 1), repeat=5):
        f = next((x for x in e if x), 0)
        if f == 1 and sorted((e.count(1), e.count(-1))) in ([2, 3], [2, 2]): types.append(np.array(e, float))
    M = len(types); P = rng.normal(size=(4000, d)); P /= np.linalg.norm(P, axis=1)[:, None]
    pts = [P[0]]
    while len(pts) < M: pts.append(P[np.argmin(np.max(P@np.array(pts).T, axis=1))])
    pts = np.array(pts); D = np.array([min(np.linalg.norm(pts[s]-pts[t]) for t in range(M) if t != s) for s in range(M)])
    ch = []
    for s, e in enumerate(types):
        z0 = np.where(e > 0, 1/(e > 0).sum(), np.where(e < 0, 1/(e < 0).sum(), .5))      # positive, relation 0
        ns = np.linalg.svd(np.vstack([e, z0]))[2][2:]                                  # orthonormal basis of a complement L'
        tau = 1.
        while True:
            Z = np.c_[z0/tau, ns.T, np.zeros((5, 2))]                                   # z = Z x, x orthonormal coordinates in R^6
            nr = -Z/np.linalg.norm(Z, axis=1)[:, None]
            if max(np.linalg.norm(nr-np.array([-1, 0, 0, 0, 0, 0]), axis=1)) <= D[s]**2/8: break
            tau /= 1.2
        R = 1.01*np.linalg.norm(Z, axis=1).max(); f = np.array([-1., 0, 0, 0, 0, 0])
        w = f-pts[s]; O = np.eye(6)-2*np.outer(w, w)/(w@w) if w@w > 1e-20 else np.eye(6)   # reflection f -> p_s
        rad = math.sqrt((R*tau/z0.min()*2)**2+8)+max(1, np.linalg.norm(np.linalg.pinv(Z[:, 1:4]), 2)*R*6)
        ch.append((e, Z, R, O, D[s]**2/8/rad))
    bad = -1e9; cnt = 0
    for t, (e, Z, R, O, rho) in enumerate(ch):
        A = np.vstack([-Z, Z]); b = np.r_[np.zeros(5), np.full(5, R)]; bd = [(None, None)]*4+[(-2, 2)]*2
        for s, (e2, Z2, R2, O2, rho2) in enumerate(ch):
            for i in range(5):    # max over T_t(K_t) of -z_i in chart s (should be <= 0)
                g = -Z2[i]/np.linalg.norm(Z2[i]); obj = rho*(O2.T@O).T@g; c0 = g@O2.T@(pts[t]-pts[s])
                r = linprog(-obj, A_ub=A, b_ub=b, bounds=bd); assert r.status == 0; cnt += 1
                if s != t: bad = max(bad, c0-r.fun)
    print(f'glue: {M} charts in R^6, {cnt} LPs, largest value of a foreign block in a cone inequality {bad:.4f} (must be <= 0)', flush=True)
    err = 0; used = set(); pyr = 0
    for _ in range(300):
        while True:
            u = rng.normal(size=(5, 3))
            if random.random() < .3: u[4] = u[0]+u[2]-u[1]                             # four coplanar polar points: square pyramid type
            u *= np.array([1, 1, 10**rng.uniform(-3, 0)])
            c = np.linalg.svd(np.c_[np.ones(5), u].T)[2][-1]; c = np.where(abs(c) < 1e-10, 0, c)
            try: H = HalfspaceIntersection(np.c_[u, -np.ones(5)], np.zeros(3))
            except Exception: continue
            V = H.intersections
            if not np.isfinite(V).all() or (V@u.T).max() > 1+1e-6 or sorted((sum(c > 0), sum(c < 0))) not in ([2, 3], [2, 2]): continue
            if any(sum(abs(V@u[i]-1) < 1e-6) < 3 for i in range(5)): continue
            from scipy.spatial import ConvexHull
            hh = ConvexHull(u)
            if len(hh.vertices) != 5 or (hh.equations[:, -1] > -1e-9).any(): continue
            break
        sg = np.sign(c); sg = sg*next(x for x in sg if x)
        s = next(i for i, x in enumerate(types) if (x == sg).all()); used.add(s); pyr += int((sg == 0).any())
        dm = max(np.linalg.norm(p-q) for p in V for q in V); V = V/dm; u = u*dm
        lam = np.where(c == 0, 1, abs(c)); e, Z, R, O, rho = ch[s]
        Lin = np.linalg.pinv(Z)@(-lam[:, None]*u); con = np.linalg.pinv(Z)@lam            # psi in orthonormal coordinates
        assert np.abs(Z@con-lam).max() < 1e-7 and np.abs(Z@Lin+lam[:, None]*u).max() < 1e-6*np.abs(u).max()
        G = Lin.T@Lin; ev, E = np.linalg.eigh(G); mu = 1/ev[-1]; Bf = (E[:, :2]*np.sqrt(np.maximum(1-mu*ev[:2], 0))).T
        Lin = Lin*math.sqrt(mu); con = con*math.sqrt(mu); Lin[4:] += Bf
        X = con+V@Lin.T; z = X@Z.T
        assert z.min() > -1e-6 and z.max() < R and abs(X[:, 4:]).max() < 2 and (Z@con).min() > 0
        err = max(err, max(abs(np.linalg.norm(X[i]-X[j])-np.linalg.norm(V[i]-V[j])) for i in range(len(V)) for j in range(i)))
    print(f'glue: 300 random 3-polytopes with 5 facets ({pyr} with four coplanar polar points) lie in K_s of their chart as isometric copies; max distance error {err:.1e}; charts used {len(used)}/{M}', flush=True)

w = (sys.argv[1] if len(sys.argv) > 1 else 'all') if __name__ == '__main__' else ''
for k in ('plane', 'lower3', 'lower4', 'body', 'glue'):
    if w in (k, 'all'): globals()['t_'+k]()
