"""Independent referee checks for ../sylvester-uncond/PROOF.md.  Part A: exact (sympy rationals, flint balls).
Part B: floating-point attacks, not proofs.   Run: python check.py [A|B]   (not with -O)"""
import sys, time
import sympy as sp
from flint import arb, ctx, fmpq
which = sys.argv[1] if len(sys.argv) > 1 else "AB"
t0 = time.time()

if "A" in which:
    # A1. The polynomial, from closed-form segment moments in the VALUES y0>=y1>=y2>=0 of r (no symbolic integration).
    V, m, g, p, q = sp.symbols("V m g p q")
    y2 = sp.Poly(V, V, m, g, p, q); P = lambda e: sp.Poly(e, V, m, g, p, q)
    y1 = P(V + (m+g)*q); y0 = y1 + P(m*p); pp, qq = P(p), P(q); R = sp.Rational
    s2 = lambda L, u, v: L*(u*u + u*v + v*v)*R(1, 3)
    s4 = lambda L, u, v: L*(u**4 + u**3*v + u*u*v*v + u*v**3 + v**4)*R(1, 5)
    t1 = lambda L, u, v: L*L*(u*u + 2*u*v + 3*v*v)*R(1, 12)
    t2 = lambda L, u, v: L**3*(u*u + 3*u*v + 6*v*v)*R(1, 30)
    a = s2(pp, y0, y1) + s2(qq, y1, y2); b = s4(pp, y0, y1) + s4(qq, y1, y2)
    M1 = t1(pp, y0, y1) + t1(qq, y1, y2) + pp*s2(qq, y1, y2)
    M2 = t2(pp, y0, y1) + t2(qq, y1, y2) + 2*pp*t1(qq, y1, y2) + pp*pp*s2(qq, y1, y2)
    Q = a**6*R(243, 2000) - b**2*(M2*a - M1**2)
    co = Q.terms(); mn = min(c for _, c in co)
    print("A1 Q:", len(co), "monomials, smallest coefficient", mn, " degree", Q.total_degree())
    assert len(co) == 877 and mn == R(1, 600)
    # Equality set: V=0 is needed (a monomial in V,p only and one in V,q only), and for V=0 a monomial in g,p,q only.
    pat = {tuple(int(x > 0) for x in e) for e, _ in co}
    assert (1,0,0,1,0) in pat and (1,0,0,0,1) in pat and (0,0,1,1,1) in pat
    # the tetrahedron, exactly
    z = sp.symbols("z"); I = lambda f: sp.integrate(f, (z, 0, 1)); r = 1 - z
    A_, B_ = I(r**2), I(r**4); v = I(z**2*r**2)/A_ - (I(z*r**2)/A_)**2
    assert B_**2*v/A_**4 == R(243, 2000)

    # A2. Constants, by Sturm / exact arithmetic where possible
    y = sp.symbols("y", positive=True)
    # y^5 <= 8.35 y^3 - 27.79 on the WHOLE interval [sqrt3, 13/5]: no root of the quintic there, negative at 2
    qn = sp.Poly(y**5 - R(835, 100)*y**3 + R(2779, 100), y)
    assert qn.count_roots(R(1732, 1000), R(13, 5)) == 0 and qn.eval(2) < 0
    ctx.prec = 300; F = lambda a, b=1: arb(fmpq(a, b)); pi = arb.pi()
    X = F(2779, 335); assert 4*pi/3*X > F(104, 3); print("A2 |K| >=", (4*pi/3*X).str(8), "(M<=13/5);", F(104, 3).str(8), "(M>=13/5)")
    f3 = 3/(40*F(5).sqrt()); f2 = 1/(6*F(3).sqrt())
    c3 = (F(13, 720) - pi**2/15015)/f3/(F(9, 715)*(4*pi/3)*F(5)**F(3, 2)); assert c3 > F(8799, 10000)
    assert 1/c3 < F(11365, 10000) and F(3, 104)/f3 < F(8601, 10000) and F(1, 12)/f2 < F(8799, 10000)
    print("   (3/104)/f3 =", (F(3, 104)/f3).str(10), " c3 =", c3.str(10), " 1/c3 =", (1/c3).str(8))
    # best constant this two-case argument can give (optimal cut M, chord bound)
    import mpmath as mp
    def V2(M):
        lo, hi = mp.sqrt(3), M; k = (hi**5-lo**5)/(hi**3-lo**3); return 4*mp.pi/3*(k*lo**3-lo**5)/(k-5)
    M = mp.findroot(lambda M: V2(M) - 40*M/3, 2.6); print("   best |K| from the method: %s at M = %s" % (mp.nstr(40*M/3, 8), mp.nstr(M, 8)))
    # odd n, inequality (3), every odd n up to 999
    lam = 2*F(8799, 10000)*f2; worst = 0
    for n in range(5, 1000, 2):
        P_ = (pi/n).cos(); l = (pi/n).sin()
        L_ = ((2+P_)/3)**2; Rr = 4*lam*n*l*P_*(3+2*P_-2*P_*P_)/6; assert L_ < Rr
        worst = max(worst, float(L_/Rr))
    print("   (3) holds for odd n = 5..999, worst ratio %.5f" % worst)

    # A3. Theorem 3: the stated bound, and the same argument with the exact L_B^k/f_k
    G = lambda x: arb(x).lgamma()
    def lkap(m): return F(m, 2)*(1+F(1, m)).log() + (G(13)+G(m+1)-G(m+13)-F(m+1).log())/2
    def lf(d): return G(d+1) - F(d+1, 2)*F(d+1).log() - F(d, 2)*F(d+2).log()
    def lLB(k): return G(F(k, 2)+1) - F(k, 2)*(pi*(k+2)).log()
    def stated(d):
        m = d+1; return F(7, 4).log()/2+1+F(m, m-1).log()+((F(1).exp()/2).log()+F(m-1).log())/2+F(m-2, 2)*(F(1).exp()/(2*pi)).log()
    def exact(d, var=F(7, 4)): return var.log()/2 + lLB(d-1) - lf(d)
    ds = range(3, 1500)
    assert all(exact(d) < stated(d) for d in ds) and all(stated(d) < lkap(d+1) for d in ds if d >= 46) and not stated(45) < lkap(46)
    e1 = next(d for d in ds if exact(d) < lkap(d+1)); assert all(exact(d) < lkap(d+1) for d in ds if d >= e1)
    print("A3 stated bound works for 46 <= d < 1500 and fails at 45; with exact Gamma factors the same argument works from d =", e1)
    print("PART A PASSED (%.0f s)" % (time.time()-t0))

if "B" in which:
    import numpy as np
    from scipy.optimize import minimize
    from scipy.spatial import ConvexHull
    rng = np.random.default_rng(7)
    def seg(zz, r):
        L = np.diff(zz); u = r[:-1]; v = r[1:]; z = zz[:-1]
        A = L*(u*u+u*v+v*v)/3; B = L*(u**4+u**3*v+u*u*v*v+u*v**3+v**4)/5
        T1 = L*L*(u*u+2*u*v+3*v*v)/12; T2 = L**3*(u*u+3*u*v+6*v*v)/30
        a = A.sum(); m1 = (T1+z*A).sum()/a; m2 = (T2+2*z*T1+z*z*A).sum()/a
        return a, B.sum(), m2-m1*m1, m1
    def J(zz, r): a, b, v, _ = seg(zz, r); return b*b*v/a**4
    # B1. adversarial: concave functions >= 0 on [0,1] are mixtures of z, 1-z and tents.  Ascend in the weights AND the apexes.
    n = 24; zz = np.linspace(0, 1, n+1); gens = [1-zz, zz] + [np.minimum(zz/c, (1-zz)/(1-c)) for c in zz[1:-1]]
    Gm = np.array(gens); nt = 8; best = 0; ends = []
    def prof(x):                                    # nt tents with free apexes; works for complex steps
        w = x[:nt+2]**2; c = 1/(1+np.exp(-x[nt+2:])); c = c[np.argsort(c.real, kind="stable")]; w = np.r_[w[:2], w[2:][np.argsort((1/(1+np.exp(-x[nt+2:]))).real, kind="stable")]]
        k = np.r_[0, c, 1]; r = w[0]*(1-k)+w[1]*k
        for wj, cj in zip(w[2:], c): r = r+wj*np.where(k.real <= cj.real, k/cj, (1-k)/(1-cj))
        return k, r
    def obj(x):
        g = np.empty(x.size); f = -np.log(J(*prof(x)))
        for i in range(x.size): y = x.astype(complex); y[i] += 1e-30j; g[i] = -np.log(J(*prof(y))).imag/1e-30
        return f, g
    for _ in range(40):
        x0 = np.r_[rng.normal(size=nt+2), rng.normal(size=nt)*2]
        res = minimize(obj, x0, jac=True, method="L-BFGS-B", bounds=[(-50, 50)]*(nt+2)+[(-14, 14)]*nt, options=dict(maxiter=1500, ftol=1e-15, gtol=1e-11))
        ends.append(np.exp(-res.fun)); best = max(best, ends[-1])
    print("B1 J: best %.9f of 40 ascents, 8 free kinks (bound 0.1215); %d end above 0.12149, worst end %.6f" % (best, sum(e > .12149 for e in ends), min(ends)))
    assert best < .1215+1e-9
    m_ = 0
    for _ in range(100000):
        w = rng.exponential(size=n+1)**rng.choice([1, 4, 10]); m_ = max(m_, J(zz, w@Gm))
    print("   100000 random mixtures: max %.8f" % m_); assert m_ < .1215+1e-9
    # B2. straightening one end, Step 1
    for _ in range(300):
        r = (rng.exponential(size=n+1)**3)@Gm; r /= r.max(); lv = np.unique(np.r_[0, r]); k = r.argmax()
        lo = np.interp(lv, r[:k+1], zz[:k+1]); hi = np.interp(-lv, -r[k:], zz[k:]); w = hi-lo
        s = np.argsort(w, kind="stable"); a1, b1, v1, _ = seg(zz, r)
        # nonincreasing profile with level widths w: use reversed variable, value lv at position w
        o = np.lexsort((-lv, w)); W = np.r_[0, w[o]]; Rv = np.r_[1, lv[o]]
        a2, b2, v2, _ = seg(W, Rv); assert abs(a1-a2) < 1e-9 and abs(b1-b2) < 1e-9 and v2 >= v1-1e-12
    print("B2 Step 1 on 300 profiles: a, b unchanged, variance does not decrease")
    # B3. Case B carried out: three pieces, r(h)=0, end point moves
    for trial in range(200):
        k1, k2 = np.sort(rng.uniform(.1, .9, 2));
        if k2-k1 < .1: continue
        sl = np.cumsum(rng.exponential(size=3)+.05); L = np.array([k1, k2-k1, 1-k2]); rr = np.r_[0, np.cumsum((sl*L)[::-1])][::-1]
        rf = lambda z: np.interp(z, [0, k1, k2, 1], rr); basis = [lambda z: 1+0*z, lambda z: z, lambda z: np.maximum(z-k1, 0), lambda z: np.maximum(z-k2, 0)]
        gx, gw = np.polynomial.legendre.leggauss(8)
        def quad(f, br):
            return sum(((f((br[i+1]-br[i])*(gx+1)/2+br[i]))*gw).sum(axis=-1)*(br[i+1]-br[i])/2 for i in range(len(br)-1))
        br = [0, k1, k2, 1]; mom = lambda f, br: np.array([quad(lambda z: f(z)*z**j, br) for j in range(3)])
        Lm = np.array([mom(lambda z: rf(z)*e(z), br) for e in basis]).T
        ks = np.linalg.svd(Lm)[2][-1]; end = sum(c*e(1.) for c, e in zip(ks, basis)); ks = -ks*np.sign(end); assert abs(end) > 1e-9
        ks *= rr[0]/np.abs(ks).max(); t = 1e-3; c = t*ks
        ff = lambda c: (lambda z: rf(z)+sum(ci*e(z) for ci, e in zip(c, basis)))
        def Psi(c):
            f = ff(c); e = f(1.); ka = f(k2)      # last piece linear: zero at h1
            h1 = k2+(1-k2)*ka/(ka-e) if e < 0 else 1.
            return mom(lambda z: f(z)**2, [0, k1, k2, h1])-mom(lambda z: rf(z)**2, br), h1
        for _ in range(30):
            S, h1 = Psi(c); c = c-np.linalg.lstsq(2*Lm, S, rcond=None)[0]
        S, h1 = Psi(c); assert np.abs(S).max() < 1e-12 and h1 < 1
        f = ff(c); G2 = lambda z: 2*rf(z)**2-np.maximum(f(z), 0)**2; g = np.linspace(0, 1, 4001); Fv = G2(g); assert Fv.min() > -1e-14
        Fv = np.sqrt(np.maximum(Fv, 0)); dd = np.diff(Fv, 2); assert dd.max() < 1e-11
        bb = [0, k1, k2, h1, 1]; b0 = quad(lambda z: rf(z)**4, bb); bp = quad(lambda z: np.maximum(f(z), 0)**4, bb); bm = quad(lambda z: G2(z)**2, bb)
        assert bp+bm > 2*b0
    print("B3 Case B carried out on ~200 three-piece profiles: moments kept, both perturbed profiles concave, mean of b increases")
    # B4. symmetric bodies: Lemma 5 and |K| >= 104/3, random search and local descent
    def norm(P):
        H = ConvexHull(P); T = P[H.simplices]; v = np.abs(np.linalg.det(T))/6; s = T.sum(1)
        S = (np.einsum('i,ij,ik->jk', v, s, s)+np.einsum('i,iaj,iak->jk', v, T, T))/20; Vv = v.sum(); C = S/Vv
        Y = P@np.linalg.inv(np.linalg.cholesky(C)).T; return Vv/np.sqrt(np.linalg.det(C)), np.linalg.norm(Y, axis=1).max()
    cube = np.array([[1,1,1],[1,1,-1],[1,-1,1],[1,-1,-1]], float); octa = np.eye(3)
    f1 = lambda P: (lambda x: x[0]/(40*x[1]/3))(norm(np.r_[P, -P])); f0 = lambda P: norm(np.r_[P, -P])[0]
    for name, f, lim in (("|K|/(40M/3)", f1, 1.), ("|K|", f0, 104/3)):
        lo = 1e9
        for start in range(24):
            P = octa if start < 5 else cube if start < 10 else rng.normal(size=(rng.integers(3, 9), 3))
            if start % 5 in (1, 2): P = np.r_[P, .6*rng.normal(size=(3, 3))/2]
            P = P*(1+.05*rng.normal(size=P.shape)*(start % 5 > 0)); cur = f(P); st = .1
            for _ in range(700):
                N_ = P+st*rng.normal(size=P.shape)*(rng.random(P.shape) < .4); val = f(N_)
                if val < cur: P, cur = N_, val
                else: st = max(st*.99, 1e-4)
            lo = min(lo, cur)
        print("B4 min of %s over 24 descents: %.6f (proved lower bound %.6f)" % (name, lo, lim)); assert lo > lim-1e-9
    # B5. inside Lemma 5: N convex, |N| = V/(2M), I <= (9/5) Cov N, det(Cov N)^(1/2) <= |N|/12
    wc = 9; wb = 9
    for it in range(60):
        P = octa if it == 0 else cube if it == 1 else rng.normal(size=(rng.integers(3, 9), 3)); P = np.r_[P, -P]
        H = ConvexHull(P); T = P[H.simplices]; v = np.abs(np.linalg.det(T))/6; s = T.sum(1); Vv = v.sum()
        C = (np.einsum('i,ij,ik->jk', v, s, s)+np.einsum('i,iaj,iak->jk', v, T, T))/20/Vv
        Y = P@np.linalg.inv(np.linalg.cholesky(C)).T; Vn = Vv/np.sqrt(np.linalg.det(C)); H = ConvexHull(Y); eq = H.equations
        i = np.linalg.norm(Y, axis=1).argmax(); Mm = np.linalg.norm(Y[i]); O = np.linalg.svd(Y[i:i+1]/Mm)[2]; nu, nq, nd = eq[:, :3]@O[0], eq[:, :3]@O[1:].T, eq[:, 3]
        th = np.linspace(0, 2*np.pi, 721)[:-1]; ss = np.linspace(0, Mm*1.0001, 1201); rad = []
        for ph in th:
            c0 = nq@np.array([np.cos(ph), np.sin(ph)]); num = -nd[:, None]-np.outer(c0, ss); up = np.full(ss.size, 1e9); dn = -up.copy()
            for a_, nn in zip(nu, num):
                if a_ > 1e-9: up = np.minimum(up, nn/a_)
                elif a_ < -1e-9: dn = np.maximum(dn, nn/a_)
                else: up = np.where(nn < -1e-9, -1e9, up)
            Gs = np.maximum(up-dn, 0); rad.append(np.sqrt(2*np.trapezoid(Gs*ss, ss)/(2*Mm)))
        rad = np.array(rad); u = np.c_[np.cos(th), np.sin(th)]; N = rad[:, None]*u; dt = th[1]
        aN = (rad**2).sum()*dt/2; CN = np.einsum('i,ij,ik->jk', rad**4/4, u, u)*dt/aN; ev = np.linalg.eigvalsh(CN)
        E_ = np.roll(N, -3, 0)-N; cr = E_[:, 0]*np.roll(E_, -3, 0)[:, 1]-E_[:, 1]*np.roll(E_, -3, 0)[:, 0]; assert cr.min() > -1e-5
        assert abs(aN/(Vn/(2*Mm))-1) < 3e-3; wc = min(wc, 1.8*ev[0]); wb = min(wb, aN/12/np.sqrt(np.linalg.det(CN)))
    print("B5 60 symmetric polytopes: N convex, |N| = |K|/2M; min of (9/5) min eig Cov N = %.4f (>= 1), min of |N|/(12 det^1/2) = %.4f (>= 1)" % (wc, wb))
    assert wc > .997 and wb > .997
    # B6. S by simulation for the bodies of Theorem 1 and some order-3 ones
    def sample(P, N_):
        H = ConvexHull(P); c = P.mean(0); T = P[H.simplices]-c; v = np.abs(np.linalg.det(T)); i = rng.choice(len(v), N_, p=v/v.sum())
        w = rng.exponential(size=(N_, 4)); w /= w.sum(1)[:, None]; return np.einsum('ia,iaj->ij', w[:, :3], T[i]), v.sum()/6
    ng = lambda n: np.array([[np.cos(2*np.pi*k/n), np.sin(2*np.pi*k/n), 0] for k in range(n)]); ez = np.array([[0, 0, 1.]])
    Sd = 13/720-np.pi**2/15015; print("B6 S(K)/S(simplex), standard error about 0.002:")
    for name, P, thm in (("tetrahedron", np.r_[octa, 0*ez], 0), ("cube", np.r_[cube, -cube], 1), ("octahedron", np.r_[octa, -octa], 1), ("square pyramid", np.r_[ng(4), ez], 1),
                     ("pentagonal pyramid", np.r_[ng(5), ez], 1), ("cone", np.r_[ng(80), ez], 1), ("triangular prism", np.r_[ng(3), ng(3)+ez], 1),
                     ("triangular bipyramid", np.r_[ng(3), ez, -ez], 1), ("triangular frustum", np.r_[ng(3), .3*ng(3)+.7*ez], 0)):
        X, Vv = sample(P, 1200000); X = X.reshape(-1, 4, 3); d = np.abs(np.linalg.det(X[:, 1:]-X[:, :1]))/6/Vv; print("   %-21s %.4f" % (name, d.mean()/Sd)); assert not thm or d.mean() < .99*Sd
    # B7. Section 7: v <= 7/4 for densities r^k, r concave, sup = integral = 1
    wv = 0
    for _ in range(3000):
        k = int(rng.integers(2, 80)); r = (rng.exponential(size=n+1)**4)@Gm if rng.random() < .7 else (1-zz)+rng.random()*.1
        x = np.linspace(0, 1, 4001); ph = (np.interp(x, zz, r)/r.max())**k; a = np.trapezoid(ph, x); m1 = np.trapezoid(ph*x, x)/a; wv = max(wv, (np.trapezoid(ph*x*x, x)/a-m1*m1)/a**2)
    print("B7 largest v R^{2k}/a^2 = %.4f (bound used 1.75)" % wv); assert wv < 1.75
    print("PART B PASSED (%.0f s)" % (time.time()-t0))
