#!/usr/bin/env python3
"""Referee's numerical tests (floating point / multiprecision; exploration, not proof).
 A  identities (3)-(5) and Lemma 2: direct computation, adversarial minimisation of (ds/dt - c0 a)/a
 B  kernel q from the spectral series in mpmath: PDE-free cross-check (d=1 images, d=3 l-sum vs normalisation int q dm = 1)
 C  diagonal strictly increasing, d=1,2,3, down to r=0 and up to r=0.999
 D  two-point inequality near the centre / sphere / nearly equidistant; and its FAILURE if |x|<=|x'| is dropped
 E  mirror-coupled Euler paths, d=2: sigma nondecreasing up to a discretisation error that shrinks with the step
"""
import numpy as np, mpmath as mp, time
from scipy.special import jv, eval_gegenbauer, gammaln
from scipy.optimize import brentq, minimize
rng = np.random.default_rng(20261225)
T0 = time.time()

def zeros(mu, xmax):
    if abs(mu+.5) < 1e-14: return np.arange(.5, xmax/np.pi)*np.pi
    x = np.arange(max(mu, .3), xmax, .1); f = jv(mu, x)
    i = np.where(f[:-1]*f[1:] < 0)[0]
    return np.array([brentq(lambda u: jv(mu, u), x[k], x[k+1], xtol=1e-14) for k in i])

def G_of(d):
    nu = d/2-1; j = zeros(nu, 40+nu)[0]
    def G(q):
        s = np.sqrt(np.maximum(q, 1e-12)); return j*jv(nu+1, j*s)/jv(nu, j*s)/s
    ks = (zeros(nu, 600)/j)**2
    return G, 2*np.sum((ks[1:]-1)/ks[1:]**2), j

# ---------- A
for d in (2, 3, 5):
    G, c0, _ = G_of(d)
    # configuration in the plane/3-space spanned by n, mu, z_perp: coordinates (n, mu-dir, rest)
    def val(p, full=False):
        a, l, m, s, th = np.exp(p[0]), np.exp(p[1]), np.exp(p[2]), np.exp(p[3]), p[4]
        X = np.array([a-l/2, m]); Y = np.array([a+l/2, m])
        zr = 1-(a+s)**2
        if min(a, l) < 1e-4 or Y@Y >= 1-1e-5 or zr <= 0: return 1e3   # smaller a, l: only cancellation error (checked in 50 digits)
        z = np.array([a+s, np.sqrt(zr)*np.tanh(th)])      # |z|<1
        bX, bY = -G(X@X)*X, -G(Y@Y)*Y
        n = np.array([1., 0]); db = bY-bX; dn = (db-(db@n)*n)/l
        ds = -.5*(bX+bY)@n+(z-(X+Y)/2)@dn
        return (ds/a-c0)/(G(X@X)+G(Y@Y))
    best = 1e3
    for _ in range(60):
        p0 = np.concatenate([np.log(rng.random(4)*.4+1e-3), rng.normal(size=1)*2])
        r = minimize(val, p0, method='Nelder-Mead', options=dict(maxiter=1500, xatol=1e-7, fatol=1e-11))
        best = min(best, r.fun)
    print(f"A d={d} c0={c0:.4f}: min of (sigma'/a - c0)/(G0+G1) over adversarial search = {best:.3e}")
    assert best > -1e-7

# ---------- spectral kernel
def modes(d, t):
    nu = d/2-1; j = zeros(nu, 40+nu)[0]; X = np.sqrt(j*j+70/t); out = []; l = 0
    while True:
        if d == 1 and l == 2: break
        z = zeros(nu+l, X)
        if len(z) == 0: break
        out.append((l, z)); l += 1
    return nu, j, out
def area(d): return 2*np.pi**(d/2)/np.exp(gammaln(d/2))
def ang(d, l, c):
    if d == 1: return .5*(1 if l == 0 else c)
    if d == 2: return (1 if l == 0 else 2)*np.cos(l*np.arccos(np.clip(c, -1, 1)))/area(2)
    nu = d/2-1; return (l+nu)/nu*eval_gegenbauer(l, nu, c)/area(d)
def phi(d, j, r): nu = d/2-1; return r**(-nu)*jv(nu, j*r)
def q(d, t, r1, r2, c, M):      # e^{lam t}p_t/(phi phi)
    nu, j, out = M; tot = 0
    for l, zs in out:
        for z in zs:
            tot = tot+np.exp(-(z*z-j*j)*t)*2/jv(nu+l+1, z)**2*(r1*r2)**(-nu)*jv(nu+l, z*r1)*jv(nu+l, z*r2)*ang(d, l, c)
    return tot/(phi(d, j, r1)*phi(d, j, r2))

# ---------- B
for t in (.01, .2):
    M = modes(1, t); x, y = .3, .6
    im = sum((-1)**k*np.exp(-(y-((-1)**k*x+2*k))**2/(4*t)) for k in range(-12, 13))/np.sqrt(4*np.pi*t)
    v = q(1, t, x, y, 1., M)*phi(1, M[1], x)*phi(1, M[1], y)*np.exp(-M[1]**2*t)
    print("B d=1 images vs series", im, v); assert abs(im-v) < 1e-10*abs(im)
for d in (2, 3):
    t = .03; M = modes(d, t); g, w = np.polynomial.legendre.leggauss(60); r = (g+1)/2; wr = w/2
    th = (g+1)*np.pi/2; wt = w*np.pi/2; R, TH = np.meshgrid(r, th, indexing='ij')
    A = area(d-1) if d > 2 else 2
    I = np.sum(q(d, t, .7, R, np.cos(TH), M)*phi(d, M[1], R)**2*R**(d-1)*np.sin(TH)**(d-2)*wr[:, None]*wt[None, :])*A
    print("B d=%d int q dm ="%d, I); assert abs(I-1) < 1e-8

# ---------- C   (use relative increments; long times in mpmath since the variation is e^{-gap t})
for d in (1, 2, 3):
    for t in (.003, .01, .03, .1, .3):
        M = modes(d, t); r = np.concatenate([[.004, .01, .02], np.linspace(.04, .96, 47), [.98, .99, .999]])
        v = q(d, t, r, r, np.ones_like(r), M); inc = np.diff(v)/v[:-1]
        print(f"C d={d} t={t}: min rel. increment {inc.min():.2e} at r={r[inc.argmin()]:.3f}, value ratio end/start {v[-1]/v[0]:.4g}")
        assert inc.min() > -1e-12
mp.mp.dps = 40
def diag_mp(d, t, r):
    nu = mp.mpf(d)/2-1; tot = mp.mpf(0); lam = mp.besseljzero(nu, 1)**2 if d > 1 else (mp.pi/2)**2
    for l in range(0, 2 if d == 1 else 5):
        for k in range(1, 4):
            mu = nu+l
            z = (k-mp.mpf(1)/2)*mp.pi if mu < 0 else mp.besseljzero(mu, k)
            D = mp.mpf(1)/2 if d == 1 else (1 if l == 0 else 2) if d == 2 else 2*l+1
            tot += mp.exp(-(z*z-lam)*t)*D/mp.besselj(mu+1, z)**2*mp.besselj(mu, z*r)**2
    return tot/mp.besselj(nu, mp.sqrt(lam)*r)**2
for d in (1, 2, 3):
    v = [diag_mp(d, mp.mpf(1), mp.mpf(x)) for x in ('.001', '.01', '.1', '.3', '.5', '.7', '.9', '.99', '.999')]
    print("C(mp) d=%d t=1 increments"%d, [mp.nstr(v[i+1]-v[i], 3) for i in range(8)]); assert all(v[i] < v[i+1] for i in range(8))

# ---------- D
def norm(u): return np.linalg.norm(u, axis=1)
for d in (1, 2, 3):
    worst, viol = 1, 0
    for t in (.01, .03, .1, .3):
        M = modes(d, t); n = 3000
        v = rng.normal(size=(3, n, d)); v /= np.linalg.norm(v, axis=2)[:, :, None]
        rad = np.where(rng.random((3, n)) < .5, 1-.999*rng.random((3, n))**3, rng.random((3, n))**2*.99+1e-3)
        x, y, z = v*rad[:, :, None]
        s = rng.random(n) < .5; y[s] = x[s]+rng.normal(size=(s.sum(), d))*.02       # close pairs
        e = rng.random(n) < .4                                                     # nearly equidistant z
        nn = (y-x)/norm(y-x)[:, None]; z[e] += (((x+y)/2-z)*nn).sum(1)[e][:, None]*nn[e]
        keep = (norm(y) < .999) & (norm(z) < .999); x, y, z = x[keep], y[keep], z[keep]
        sw = norm(x) > norm(y); x[sw], y[sw] = y[sw].copy(), x[sw].copy()
        near = norm(z-y) <= norm(z-x)+1e-14
        cc = lambda u, w: np.clip((u*w).sum(1)/norm(u)/norm(w), -1, 1)
        A, B = q(d, t, norm(x), norm(z), cc(x, z), M), q(d, t, norm(y), norm(z), cc(y, z), M)
        sc = np.sqrt(q(d, t, norm(z), norm(z), np.ones(len(z)), M)*np.maximum(q(d, t, norm(x), norm(x), np.ones(len(z)), M), q(d, t, norm(y), norm(y), np.ones(len(z)), M)))
        g = (B-A)/sc; worst = min(worst, g[near].min())
        # hypothesis |x|<=|x'| dropped: nearer point y has SMALLER norm  -> swap roles where x is the nearer one
        viol += int(np.sum((-g[~near]) < -1e-9))
    print(f"D d={d}: min normalised (q(x',z)-q(x,z)) = {worst:.2e};  violations when the nearer point is the more central one: {viol}")
    assert worst > -1e-10

# ---------- E   (150 coupled Euler paths; decreasing steps are discretisation error and must die out with h)
G,c0,_=G_of(2)
for h in (4e-5,1e-5):
    g2=np.random.default_rng(11); D=[]
    for rep in range(150):
        while True:
            X,Y,z=(g2.random((3,2))*2-1)*.68
            if X@X<=Y@Y and np.linalg.norm(z-Y)<np.linalg.norm(z-X): break
        n=(Y-X)/np.linalg.norm(Y-X); s=(z-(X+Y)/2)@n
        for w in g2.normal(size=(int(.06/h),2))*np.sqrt(h):
            X0,Y0,so=X,Y,s
            X=X+w-G(X@X)*X*h; Y=Y+w-2*(w@n)*n-G(Y@Y)*Y*h
            l=np.linalg.norm(Y-X)
            if l<.03 or max(X@X,Y@Y)>.9995: break
            n=(Y-X)/l; s=(z-(X+Y)/2)@n
            if s<so-1e-13: D.append((so-s,np.linalg.norm(Y0-X0),1-X0@X0,1-Y0@Y0,l))
    D.sort(reverse=True); print("E h =",h,"steps on which sigma decreased:",len(D)); [print("   drop %.1e  l %.3f  1-|X|^2 %.4f 1-|X'|^2 %.4f new l %.3f"%u) for u in D[:4]]
print("total seconds", round(time.time()-T0))
