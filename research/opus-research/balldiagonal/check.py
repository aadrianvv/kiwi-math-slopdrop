#!/usr/bin/env python3
"""Numerical sanity checks for PROOF.md (floating point; not part of the proof).

A. G(q)(1-q) nonincreasing, G(r^2) = -phi'(r)/(r phi(r)); series vs. Bessel quotient.
B. ds/dt >= c a on random configurations (Lemma 2), with the lower bound of Lemma 2.
C. The one-point statement: d/dr [p(t,x,x)/phi^2] > 0, d = 1..5, many t, from the spectral series.
D. The two-point statement (Theorem 2): q_t(x',z) >= q_t(x,z) if |x'|>=|x| and |z-x'|<=|z-x|, d = 2, 3.
E. Mirror coupling: the drift formulas (6),(7) against finite differences of the two ODE drifts.
"""
import numpy as np
from scipy.special import jv, jn_zeros, gegenbauer, eval_gegenbauer
from scipy.optimize import brentq
rng = np.random.default_rng(1)

def zeros(mu, n):
    """first n positive zeros of J_mu, mu >= -1/2"""
    if abs(mu + .5) < 1e-14:
        return (np.arange(1, n+1) - .5)*np.pi
    out, x, h = [], max(mu, 0) + 1e-3, 0.05
    f = lambda z: jv(mu, z)
    a, fa = x, f(x)
    while len(out) < n:
        b = a + h; fb = f(b)
        if fa*fb < 0: out.append(brentq(f, a, b, xtol=1e-14))
        a, fa = b, fb
    return np.array(out)

# --- A
for d in range(1, 9):
    nu = d/2 - 1; j = zeros(nu, 1)[0]
    r = np.linspace(.01, .999, 400)
    g = j*jv(nu+1, j*r)/jv(nu, j*r)/r            # -phi'/(r phi)
    h = g*(1-r*r)
    assert np.all(np.diff(h) < 0), d
    ks = zeros(nu, 400)/j
    ser = 2*np.sum(1/(ks[None, :]**2 - r[::40, None]**2), axis=1) + 2*j*j/np.pi**2/400  # crude tail
    assert np.max(np.abs(ser/g[::40]-1)) < 2e-3, d
print("A ok: G(q)(1-q) strictly decreasing, d=1..8; series agrees")

def make(d):
    nu = d/2-1; j = zeros(nu, 1)[0]
    c0 = 2*np.sum((lambda k: (k-1)/k**2)((zeros(nu, 60)[1:]/j)**2))
    G = lambda q: j*jv(nu+1, j*np.sqrt(q))/jv(nu, j*np.sqrt(q))/np.sqrt(q)
    return G, c0

# --- B, E
worst = np.inf
for d in (2, 3, 4):
    G, c0 = make(d); cnt = 0
    while cnt < 60000:
        v = rng.normal(size=(3, d)); v /= np.linalg.norm(v, axis=1)[:, None]
        rad = 1-rng.random(3)**rng.choice([1, 3, 6])*.999
        X, Y, z = v*rad[:, None]
        if rng.random() < .3: Y = X+rng.normal(size=d)*.01
        if np.dot(X, X) > np.dot(Y, Y): X, Y = Y, X
        if np.dot(Y, Y) >= .999999 or np.dot(z-Y, z-Y) > np.dot(z-X, z-X): continue
        cnt += 1
        gX, gY = G(X@X), G(Y@Y)
        bX, bY = -gX*X, -gY*Y
        l = np.linalg.norm(Y-X); n = (Y-X)/l; m = (X+Y)/2
        dn = ((bY-bX)-((bY-bX)@n)*n)/l
        ds = -.5*(bX+bY)@n + (z-m)@dn
        a = m@n
        worst = min(worst, (ds - c0*a)/(a*(gX+gY)))
        # E: H is moved only by drift
        if cnt < 200:
            e = 1e-7
            def s(X, Y):
                l = np.linalg.norm(Y-X); n = (Y-X)/l; return (z-(X+Y)/2)@n
            if l > .05 and max(gX, gY) < 50:
                fd = (s(X+e*bX, Y+e*bY)-s(X-e*bX, Y-e*bY))/(2*e)
                assert abs(fd-ds) < 1e-4*(1+abs(ds)), (fd, ds)
                w = rng.normal(size=d)*1e-4; Rw = w-2*(w@n)*n
                assert abs(s(X+w, Y+Rw)-s(X, Y)) < 1e-10
print("B,E ok: min of (ds/dt - c0 a)/(a(G+G')) =", worst); assert worst > -1e-9

# --- C, D : spectral series; psi_{l,k}(r)=N r^{-nu} J_{nu+l}(j r)
def table(d, t):
    nu = d/2-1; lam1 = zeros(nu, 1)[0]**2; tab = []
    cut = lam1 + 60/t; l = 0
    while True:
        zs = zeros(nu+l, max(2, int(np.sqrt(cut)/np.pi)+3)); zs = zs[zs**2 < cut]
        if len(zs) == 0: break
        tab.append((l, zs)); l += 1
        if d == 1 and l == 2: break
    return nu, lam1, tab
def q(d, t, r1, r2, cos):
    nu, lam1, tab = table(d, t)
    phi = lambda r: r**(-nu)*jv(nu, np.sqrt(lam1)*r)
    tot = 0.
    for l, zs in tab:
        if d == 1: ang = .5*(1 if l == 0 else cos)
        elif d == 2: ang = (1 if l == 0 else 2)*np.cos(l*np.arccos(np.clip(cos, -1, 1)))/(2*np.pi)
        else: ang = (l+nu)/nu*eval_gegenbauer(l, nu, cos)   # area constant dropped
        for z0 in zs:
            tot = tot+np.exp(-(z0**2-lam1)*t)*2/jv(nu+l+1, z0)**2*(r1*r2)**(-nu)*jv(nu+l, z0*r1)*jv(nu+l, z0*r2)*ang
    return tot/(phi(r1)*phi(r2))
for d in range(1, 6):
    for t in (.004, .01, .03, .06, .1, .2, .5):
        r = np.linspace(.03, .985, 60)
        D = q(d, t, r, r, np.ones_like(r))
        dd = np.diff(D)/D[:-1]
        assert dd.min() > (-1e-11 if t < .5 else -1e-13), (d, t, dd.min())
print("C ok: diagonal increasing for d=1..5, t from 0.004 to 0.5")
mn = 1
for d in (2, 3):
    for t in (.02, .05, .1, .3):
        X, Y, Z = [], [], []
        while len(X) < 4000:
            v = rng.normal(size=(3, d)); v /= np.linalg.norm(v, axis=1)[:, None]
            x, y, z = v*(rng.random(3)**(1/d)*.98)[:, None]
            if x@x > y@y: x, y = y, x
            if (z-y)@(z-y) <= (z-x)@(z-x): X.append(x); Y.append(y); Z.append(z)
        X, Y, Z = map(np.array, (X, Y, Z)); N = lambda u: np.linalg.norm(u, axis=1)
        c = lambda u, v: np.sum(u*v, axis=1)/N(u)/N(v)
        A = q(d, t, N(X), N(Z), c(X, Z)); B = q(d, t, N(Y), N(Z), c(Y, Z))
        scale = np.max(np.abs(B)); mn = min(mn, np.min((B-A)/scale))
        assert np.all(B-A > -1e-11*scale), (d, t, np.min((B-A)/scale))
print("D ok: two-point inequality, d=2,3; min normalised gap", mn)
