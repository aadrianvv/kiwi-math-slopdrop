#!/usr/bin/env python3
"""Tests (not part of the proof) for PROOF.md, n = 3.   usage: check_bodies.py [A|B|C|all]
A  exact rank of the derivative (flat -> polar tuple) for a corner with N facets in R^d
B  exact test of Lemma 6 (block lemma) with the charts of Section 4, including degenerate polytopes
C  numerical solution of the chart equation for perturbed polytopes, uniformly in theta; check of isometry"""
import sys, itertools, random
from fractions import Fraction as Fr
from math import cos, sin, pi
import numpy as np
from scipy.optimize import least_squares
from flint import fmpq_mat, fmpq
random.seed(5); np.random.seed(5)
def M(rows): return fmpq_mat(len(rows), len(rows[0]), [fmpq(Fr(x).numerator, Fr(x).denominator) for r in rows for x in r])
def rank(rows): return M(rows).rank()
def q(x, k=1000): return Fr(round(x*k), k)
def dot(a, b): return sum(x*y for x, y in zip(a, b))
def solve(cols, rhs):            # unique solution of sum x_i cols[i] = rhs or None (columns independent)
    A = [[c[k] for c in cols]+[rhs[k]] for k in range(len(rhs))]
    R, r = M(A).rref(); m = len(cols)
    if r != m or R[m-1, m-1] != 1: return None
    return [Fr(int(R[i, m].p), int(R[i, m].q)) for i in range(m)]
# ---------- polar tuples (vertices of a polytope with 0 inside)
def circ(k, r=1.0, ph=0.0): return [(r*cos(2*pi*i/k+ph), r*sin(2*pi*i/k+ph)) for i in range(k)]
def shapes(N, p=0.0):            # p: size of a perturbation that keeps the special structure
    g = lambda: p*np.random.uniform(-1, 1)
    S = {}
    if N == 4:
        S = dict(regular=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)], needle=[(1,0,.01),(-.5,.8,.01),(-.5,-.8,.012),(0.01,.02,-.013)],
                 flat=[(1,1,.001),(-1,1,-.001),(-1,-1,.001),(1,-1,-.0011)], longedge=[(100,1,0),(-100,1,.1),(0,-1,1),(0,-1,-1.1)])
        return {k: [tuple(x*(1+g()) for x in u) for u in v] for k, v in S.items()}
    v = np.random.normal(size=(N, 3)); v /= np.linalg.norm(v, axis=1)[:, None]
    S['sphere'] = [tuple(x) for x in v]
    c = [(x+g(), y+g()) for x, y in circ(N-2)]; h = g()
    S['prism'] = [(x, y, 0) for x, y in c]+[(0, 0, 1+h), (0, 0, -1.3)]
    S['skewprism'] = [(x, y, 0) for x, y in c]+[(.1, .2, 1+h), (.2, .1, -1.3)]
    c = [(x+g(), y+g()) for x, y in circ(N-1)]
    S['pyramid'] = [(x, y, -.4) for x, y in c]+[(.1, .05, 1+h)]
    if N % 2 == 0:
        a, b = circ(N//2), circ(N//2, ph=pi/(N//2) if N > 6 else pi/3)
        S['antiprism'] = [(x+g(), y+g(), 1) for x, y in a]+[(x, y, -1) for x, y in b]
    if N == 6: S['cube'] = [(1+g(),0,0),(-1,0,0),(0,1+g(),0),(0,-1,0),(0,0,1+g()),(0,0,-1)]
    if N == 5: S['triprism'] = S['prism']
    return S
def valid(u):                    # distinct vertices of a polytope with 0 in the interior
    from scipy.spatial import ConvexHull
    U = np.array([[float(x) for x in w] for w in u]); H = ConvexHull(U)
    return len(H.vertices) == len(u) and (H.equations[:, 3] < -1e-9).all()
def tuples(N, reps=3):
    for _ in range(reps):
        for name, S in shapes(N).items():
            u = [tuple(q(x, 10**4) for x in w) for w in S]
            if valid(u): yield name, u
# ---------- A
def partA():
    for N, d in [(4,5),(5,5),(5,6),(6,6),(7,7),(8,8),(9,8)]:
        m = d-3; best = {}
        for name, u in tuples(N, 2):
            for _ in range(4):
                v = [[Fr(random.randint(1, 40)) for _ in range(m)] for _ in range(N)]
                rows = []
                for a in range(m):                                        # L v_i: linear part B and translation c
                    for k in range(3): rows.append([v[i][a]*(1 if l == k else 0) for i in range(N) for l in range(3)])
                    rows.append([v[i][a]*u[i][l] for i in range(N) for l in range(3)])
                rows.append([x for w in u for x in w])                    # dilation
                for a, b in [(0,1),(0,2),(1,2)]:                          # rotations
                    rows.append([(w[b] if l == a else -w[a] if l == b else 0) for w in u for l in range(3)])
                for k in range(3): rows.append([w[k]*w[l] for w in u for l in range(3)])   # translations
                best[name] = max(best.get(name, 0), rank(rows))
        print(f"A N={N} d={d}: need {3*N}, flats {4*d-5}, max rank", best)
# ---------- charts (Section 4)
def chart(u):
    N = len(u); hat = [(Fr(1),)+tuple(w) for w in u]; e = (Fr(1), Fr(0), Fr(0), Fr(0)); kap = (N-5)//4 if N >= 9 else 0
    lam = [Fr(1)]*N; blocks = []; rel = []; H = None
    if kap:
        for s in (4, 3, 2):
            for I in itertools.combinations(range(N), s):
                if rank([hat[i] for i in I]) < s: continue
                h = solve([hat[i] for i in I], e)
                if h and all(h) and min(h) < 0 < max(h): H = (I, h); break
            if H: break
        assert H, "no mixed H"
        I, h = H
        for i, x in zip(I, h): lam[i] = abs(x)
        Hh = list(I)+[i for i in range(N) if i not in I][:4-len(I)]; blocks.append(Hh)
        rest = [i for i in range(N) if i not in Hh]; o = rest[0]; big = [o]; used = {o}
        for j in range(kap-1):
            J = rest[1+4*j:5+4*j]; X = [o]+J
            for s in range(2, 6):                                         # a circuit
                C = next((c for c in itertools.combinations(X, s) if rank([hat[i] for i in c]) < s), None)
                if C: break
            c = solve([hat[i] for i in C[1:]], tuple(-x for x in hat[C[0]])); c = [Fr(1)]+c
            assert all(c)
            for i, x in zip(C, c): lam[i] = abs(x)
            rel.append((C, [1 if x > 0 else -1 for x in c]))
            if o in C: big += [i for i in C if i != o]
            else: blocks.append(list(C))
            used |= set(C)
        blocks.append(big); blocks += [[i] for i in rest[1:] if i not in used]
        H = (I, [1 if x > 0 else -1 for x in h])
    else: blocks = [[i] for i in range(N)]
    return kap, lam, blocks, rel, H
def partB():
    for N in list(range(6, 15))+[17, 18]:
        cnt = {}
        for name, u in tuples(N, 4):
            kap, lam, blocks, rel, H = chart(u)
            U = [[lam[i]*x for x in u[i]] for i in range(N)]
            for C, s in rel: assert all(sum(e*lam[i]*x for i, e, x in ((i, e, ((Fr(1),)+tuple(u[i]))[k]) for i, e in zip(C, s))) == 0 for k in range(4))
            assert sorted(sum(blocks, [])) == list(range(N)) and len(blocks) >= 6
            # random T with U^T T = I: T = T1 - T0 (U^T T1 - I), T0 = U (U^T U)^-1
            Um = M(U); G = (Um.transpose()*Um).inv(); T1 = M([[random.randint(-999, 999) for _ in range(3)] for _ in range(N)])
            I3 = M([[int(i == j) for j in range(3)] for i in range(3)]); T = T1-Um*G*(Um.transpose()*T1-I3)
            assert Um.transpose()*T == I3
            rows = []
            for B in blocks:
                g = lambda a, b: sum((Um[i, a]*T[i, b]+Um[i, b]*T[i, a] for i in B), fmpq(0))
                rows.append([g(a, b) for a in range(3) for b in range(a, 3)])
            r = fmpq_mat(len(rows), 6, [x for w in rows for x in w]).rank()
            cnt.setdefault(name, []).append(r)
        print(f"B N={N} kappa={kap} dim={N-kap}:", {k: (min(v), len(v)) for k, v in cnt.items()})
# ---------- C
def build(u):                    # numerical chart data at the base tuple u; returns function solve_for(u', theta)
    N = len(u); uq = [tuple(q(x, 10**4) for x in w) for w in u]
    if N >= 6: kap, lam, blocks, rel, H = chart(uq)
    else: kap, lam, blocks, rel, H = 0, [Fr(1)]*N, [[i] for i in range(N)], [], None
    e = 1 if N <= 5 else 0
    typ = (tuple(C for C, s in rel), tuple(tuple(s) for C, s in rel), H and (H[0], tuple(H[1])))
    def lam_of(uu):              # exact solution of the linear relations for the tuple uu, same type
        hat = np.hstack([np.ones((N, 1)), np.array(uu, float)]); l = np.ones(N)
        if H:
            h = np.linalg.lstsq(hat[list(H[0])].T, np.eye(4)[0], rcond=None)[0]; l[list(H[0])] = h*np.array(H[1])
        for C, s in rel:
            c = np.linalg.lstsq(hat[list(C[1:])].T, -hat[C[0]], rcond=None)[0]; l[list(C)] = np.r_[1, c]*np.array(s)
        return l, hat
    l0, hat0 = lam_of([[float(x) for x in w] for w in uq]); assert (l0 > 0).all()
    eqs = []                     # equations of Lambda_0
    if H: r = np.zeros(N); r[list(H[0])] = H[1]; eqs.append(r)
    for C, s in rel: r = np.zeros(N); r[list(C)] = s; eqs.append(r)
    L0 = np.linalg.svd(np.array(eqs))[2][len(eqs):].T if eqs else np.eye(N)     # orthonormal basis, N x dim
    A0 = l0[:, None]*hat0[:, 1:]
    z0 = l0.copy()
    if H:                        # positive vector of Lambda_0
        for i, s in zip(*H): z0[i] = 1/sum(1 for t in H[1] if t == s)
    assert (z0 > 0).all() and all(abs(r@z0) < 1e-12 for r in eqs)
    a0, zc = L0.T@A0, L0.T@z0; dim = L0.shape[1]
    nu = np.random.normal(size=3); nu /= np.linalg.norm(nu); mu = .5
    Mm = np.eye(3)-(1-mu)*np.outer(nu, nu) if e else np.eye(3)
    best = None
    for _ in range(30):          # G positive definite on Lambda_0, a0^T G a0 = Mm, G z0 _|_ a0 : take the best conditioned of 30
        P = np.linalg.pinv(np.c_[a0, zc]); C = np.random.normal(size=(dim, dim)); K = C@(np.eye(dim)-np.c_[a0, zc]@P)
        full = np.zeros((4, 4)); full[:3, :3] = Mm; full[3, 3] = 1
        E = P+0; Gm = E.T@full@E; X = np.random.normal(size=(4, dim))@(np.eye(dim)-np.c_[a0, zc]@P)
        E = P+X*.5; Gm = E.T@full@E+K.T@K*.2
        T = Gm@a0; t = L0@T; rows = []
        for B in blocks[(1 if H else 0):]:
            g = sum(np.outer(A0[i], t[i]) for i in B); rows.append((g+g.T).ravel())
        rows.append(np.eye(3).ravel())
        if e:
            for k in range(3): g = np.outer(nu, np.eye(3)[k]); rows.append((g+g.T).ravel())
        sv = np.linalg.svd(np.array(rows))[1][5]
        if best is None or sv > best[0]: best = (sv, Gm)
    sv, G = best; pi_ = (G@zc)/(zc@G@zc)        # coordinate along z0 for the G-orthogonal splitting
    def Gth(th): R = np.eye(dim)-np.outer(zc, pi_); return R.T@G@R+th*np.outer(pi_, pi_)
    fb = blocks[(1 if H else 0):]
    def solve_for(uu, th):
        l, hat = lam_of(uu); Gt = Gth(th)
        assert (l > 0).all()
        if eqs: assert max(np.abs(r@(l[:, None]*hat)-(np.eye(4)[0] if k == 0 and H else 0)).max() for k, r in enumerate(eqs)) < 1e-9, "type changed"
        def unpack(x):
            s = np.ones(N)
            for B, y in zip(fb, x): s[B] = y
            return s*l, x[len(fb):len(fb)+3*e].reshape(e, 3), x[-1]
        def F(x):
            la, B, c = unpack(x); a = L0.T@(la[:, None]*hat[:, 1:]); S = a.T@Gt@a+B.T@B-c*np.eye(3)
            return S[np.triu_indices(3)]
        x0 = np.r_[np.ones(len(fb)), (np.sqrt(1-mu)*nu if e else []), 1.]
        r = least_squares(F, x0, xtol=1e-15, ftol=1e-15, gtol=1e-15); la, B, c = unpack(r.x)
        W = np.random.normal(size=(6, 3)); Phi = lambda w: np.r_[np.linalg.cholesky(Gt).T@L0.T@(la*(-hat[:, 1:]@w)), B@w]
        ratio = [np.linalg.norm(Phi(a)-Phi(b))/np.linalg.norm(a-b)/np.sqrt(c) for a in W[:3] for b in W[3:]]
        iso = max(abs(x-1) for x in ratio); Gi = np.linalg.inv(np.linalg.cholesky(Gt)); n = (Gi@L0.T).T; n /= np.linalg.norm(n, axis=1)[:, None]
        spread = max(np.linalg.norm(x-y) for x in n for y in n)
        return (la.min() > 0 and c > 0), np.abs(r.fun).max(), iso, np.abs(r.x-x0).max(), spread, dim+e
    return sv, solve_for
def partC():
    for N in range(4, 15):
        out = {}; fails = 0
        for name in shapes(N):
            for rep in range(3):
                st = np.random.get_state(); base = shapes(N)[name]
                if name == 'sphere' and N > 4 or not valid(base):
                    if not valid(base): continue
                sv, f = build(base)
                for th in (1, 1e-3, 1e-6):
                    if name == 'sphere': pert = [tuple(x+1e-4*np.random.uniform(-1, 1) for x in w) for w in base]
                    else: np.random.set_state(st); pert = shapes(N, 1e-4)[name]
                    ok, res, iso, mv, sp, d = f(pert, th); good = ok and res < 1e-10 and iso < 1e-7; fails += not good
                    o = out.setdefault(th, [0, 0, 0]); out[th] = [max(o[0], iso), max(o[1], mv), max(o[2], sp)]
        print(f"C N={N} d={d} failures {fails};", "; ".join(f"theta={t:g}: iso err {a:.0e}, step {b:.1e}, normal spread {c:.1e}" for t, (a, b, c) in out.items()))
w = sys.argv[1] if len(sys.argv) > 1 else 'all'
if w in 'A all'.split(): partA()
if w in 'B all'.split(): partB()
if w in 'C all'.split(): partC()
