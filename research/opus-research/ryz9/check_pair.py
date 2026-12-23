#!/usr/bin/env python3
"""Numerical experiment (floating point, NOT a certificate) for the theorem in PROOF.md.

t = 1, N = 4, j = 3, Psi* = 3 pi/8, K0: Psi0(Theta) = Psi* + eps sin(16 Theta), radius 1/cos Psi.
Builds K1 = K0 modified on the arcs [0, a] + (pi/4)Z, a = pi/16, by propagating the functional equation
towards the attracting point a and (by reflection) the repelling point 0, then recomputes the perimeters of
K1 n strip from scratch by arc length quadrature, compares with K1 rotated by pi/8, and tests convexity.
"""
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
Nn, jj = 4, 3
Ps = jj*np.pi/(2*Nn); a = np.pi/(4*Nn); om = 4*Nn
eps = 1.2e-3
eta = 3.0e-9
import sys
NPB = int(sys.argv[1]) if len(sys.argv) > 1 else 100      # steps per block; the discrepancy should fall like NPB^-4
e0 = lambda T: eps*np.sin(om*T)
de0 = lambda T: eps*om*np.cos(om*T)
def solve_plus(x):          # Theta with Theta - e0(Theta) = x
    T = x + 0*np.asarray(x)
    for _ in range(60): T = x + e0(T)
    return T
def solve_minus(x):         # Theta with Theta + e0(Theta) = x
    T = x + 0*np.asarray(x)
    for _ in range(60): T = x - e0(T)
    return T
Phi = lambda l, m: np.sqrt(l*l+(1+m)**2)-(1+m)
def G(x):                   # H_+ - H_- for K0 on the line x
    T = solve_plus(x); e = e0(T); ep = de0(T)/(1-de0(T)); l = np.tan(Ps+e); Hp = Phi(l, (1+l*l)*ep)
    T = solve_minus(x); e = e0(T); ep = de0(T)/(1+de0(T)); l = np.tan(Ps+e); Hm = Phi(l, -(1+l*l)*ep)
    return Hp-Hm

# fundamental arc D0 (in Theta), symmetric under Theta -> a - Theta
Tmap = lambda T: solve_plus(T+e0(T))
TL = brentq(lambda T: Tmap(T)-(a-T), 0, a/2); TR = a-TL
def bump(s): 
    s = np.asarray(s, float); out = np.zeros_like(s); m = np.abs(s) < 1
    out[m] = (1-s[m]**2)**8; return out
def dbump(s):
    s = np.asarray(s, float); out = np.zeros_like(s); m = np.abs(s) < 1
    out[m] = -16*s[m]*(1-s[m]**2)**7; return out
mid, hw = (TL+TR)/2, 0.95*(TR-TL)/2
def length(e_of, n=8001):
    T = np.linspace(TL, TR, n); cs = CubicSpline(T, e_of(T))
    P = Ps+cs(T); d = cs(T, 1); r = 1/np.cos(P); f = r*np.sqrt(1+(np.tan(P)*d)**2)
    h = T[1]-T[0]; return h/3*(f[0]+f[-1]+4*f[1:-1:2].sum()+2*f[2:-1:2].sum())
al = lambda T, mu: eta*(dbump((T-mid)/hw)+mu*bump((T-mid)/hw))
L0 = length(e0)
mu = brentq(lambda m: length(lambda T: e0(T)+al(T, m))-L0, -3, 3, xtol=1e-14)
print(f"eps={eps} eta={eta} D0=[{TL:.6f},{TR:.6f}] mu={mu:.6e} length defect={length(lambda T: e0(T)+al(T,mu))-L0:.1e}")

def forward(e_of, npb=NPB, dmin=2e-4):
    """returns (Theta, e) samples of the new curve from D0 to near the attracting point a"""
    T = np.linspace(TL, TR, 4001); cs = CubicSpline(T, e_of(T)); x = T-cs(T)
    ep = cs(T, 1)/(1-cs(T, 1)); lam = (1-om*eps)/(1+om*eps); ds = -np.log(lam)/npb
    X, E, D = list(x), list(cs(T)), list(ep)
    x1 = x[-1]; s = -np.log(a-x1); l = np.tan(Ps+E[-1])
    def lag(xs, F, i, xq):           # cubic Lagrange around index i
        i = min(max(i-1, 0), len(xs)-4); xx = xs[i:i+4]; r = 0.0
        for p in range(4):
            c = 1.0
            for q in range(4):
                if q != p: c *= (xq-xx[q])/(xx[p]-xx[q])
            r += c*F[i+p]
        return r
    ptr = 0
    def rhs(xq, lq):
        nonlocal ptr
        while ptr < len(X)-2 and X[ptr+1]+2*E[ptr+1] < xq: ptr += 1
        while ptr > 0 and X[ptr]+2*E[ptr] > xq: ptr -= 1
        z = X[ptr]
        for _ in range(30):
            ez = lag(X, E, ptr, z); dz = lag(X, D, ptr, z); st = (z+2*ez-xq)/(1+2*dz); z -= st
            if abs(st) < 1e-15: break
        ez = lag(X, E, ptr, z); dz = lag(X, D, ptr, z); lm = np.tan(Ps+ez); em = dz/(1+2*dz)
        Q = float(G(np.array(xq)))+Phi(lm, -(1+lm*lm)*em)
        return (lq*lq-Q*Q)/(2*Q)-1
    xc = x1
    while a-xc > dmin:
        s2 = s+ds; xn = a-np.exp(-s2); h = xn-xc
        k1 = rhs(xc, l); k2 = rhs(xc+h/2, l+h/2*k1); k3 = rhs(xc+h/2, l+h/2*k2); k4 = rhs(xn, l+h*k3)
        l += h/6*(k1+2*k2+2*k3+k4); xc = xn; s = s2
        X.append(xc); E.append(np.arctan(l)-Ps); D.append(rhs(xc, l)/(1+l*l))
    X, E = np.array(X), np.array(E)
    return X+E, E
fT, fe = forward(lambda T: e0(T)+al(T, mu))
bT, be = forward(lambda T: e0(a-T)+al(a-T, mu)); bT, be = (a-bT)[::-1], be[::-1]
k = np.searchsorted(fT, TR+1e-12); m = np.searchsorted(bT, TL-1e-12)
Tm = np.linspace(TL, TR, 4001)
TT = np.concatenate([bT[:m], Tm, fT[k:]]); al_all = np.concatenate([be[:m], e0(Tm)+al(Tm, mu), fe[k:]])-e0(TT)
print("max |alpha| = %.3e ; |alpha| near the ends (dist 2e-4): %.1e, %.1e" % (abs(al_all).max(), abs(al_all[0]), abs(al_all[-1])))
for d in (1e-2, 3e-3, 1e-3, 3e-4):
    w = (a-TT < d) & (a-TT > d/1.5); print("   sup|alpha| at distance ~%.0e from attractor: %.2e" % (d, abs(al_all[w]).max()))
spc = CubicSpline(TT, al_all)
def sp(T, der=0):           # spline, with a cubic taper to 0 on the last 2e-4 next to each fixed point
    T = np.asarray(T, float); out = spc(np.clip(T, TT[0], TT[-1]), der)
    for w, m, sg in ((TT[0], T < TT[0], 1.0), (a-TT[-1], T > TT[-1], -1.0)):
        z = (T if sg > 0 else a-T)/w; v = al_all[0] if sg > 0 else al_all[-1]
        g = [z*z*(3-2*z), sg*(6*z-6*z*z)/w, (6-12*z)/w**2][der]; out = np.where(m, v*g, out)
    return out
def alpha(T, der=0):
    T = np.mod(T, np.pi/Nn); return np.where(T < a, sp(np.minimum(T, a), der), 0.0)
Psi = lambda T, on=1: Ps+e0(T)+on*alpha(T)
dPsi = lambda T, on=1: de0(T)+on*alpha(T, 1)
ddPsi = lambda T, on=1: -eps*om**2*np.sin(om*T)+on*alpha(T, 2)
T = np.linspace(0, np.pi/Nn, 200001)
conv = np.cos(Psi(T))*(1-dPsi(T)**2)-np.sin(Psi(T))*ddPsi(T)
print("convexity: min of u+u'' = %.4f (must be > 0); same for K0: %.4f" % (conv.min(), (np.cos(Psi(T,0))*(1-dPsi(T,0)**2)-np.sin(Psi(T,0))*ddPsi(T,0)).min()))
gx, gw = np.polynomial.legendre.leggauss(8)
br = np.unique(np.concatenate([np.linspace(0, np.pi/Nn, 4001), TT[::1]]))
def seg(A, B, on):
    A = np.atleast_1d(A); B = np.atleast_1d(B); t = (A+B)/2+np.outer(gx, (B-A)/2)
    P = Psi(t, on); return ((B-A)/2*(gw[:, None]*np.sqrt(1+(np.tan(P)*dPsi(t, on))**2)/np.cos(P)).sum(0))
def make(on):
    cum = np.concatenate([[0], np.cumsum(seg(br[:-1], br[1:], on))]); per = cum[-1]
    def S(T0):
        q = np.floor(T0/(np.pi/Nn)); r = T0-q*np.pi/Nn; i = min(np.searchsorted(br, r, side='right')-1, len(br)-2)
        return q*per+cum[i]+seg(br[i], r, on)[0]
    def F(ph):        # perimeter of K n {|<x,(cos ph, sin ph)>| <= 1}
        p = brentq(lambda T: T-Psi(T, on)-ph, ph, ph+np.pi/2, xtol=1e-15, rtol=1e-15)
        q = brentq(lambda T: T+Psi(T, on)-ph, ph-np.pi/2, ph, xtol=1e-15, rtol=1e-15)
        return 2*Nn*per-2*(S(p)-S(q)-np.tan(Psi(p, on))-np.tan(Psi(q, on)))
    return F, per
F1, p1 = make(1); F0, p0 = make(0)
ph = np.linspace(0, np.pi/Nn, 400, endpoint=False)+1e-4
v1 = np.array([F1(x) for x in ph]); vr = np.array([F1(x-np.pi/8) for x in ph]); v0 = np.array([F0(x) for x in ph])
r = lambda T, on: 1/np.cos(Psi(T, on))
print("sup |rho_K1 - rho_K1rot| = %.3e" % abs(r(T, 1)-r(T-np.pi/8, 1)).max())
print("sup over 400 directions |F_K1 - F_K1rot| = %.3e" % abs(v1-vr).max())
print("oscillation of F_K1 - F_K0 = %.3e ; oscillation of F_K1 itself = %.3e" % (np.ptp(v1-v0), np.ptp(v1)))
# control: same bump without propagation (alpha only on D0)
sp_full = sp
sp = CubicSpline(Tm, al(Tm, mu)); base = alpha
def alpha(T, der=0):
    T = np.mod(T, np.pi/Nn); return np.where((T > TL) & (T < TR), sp(np.clip(T, TL, TR), der), 0.0)
Fc, _ = make(1); vc = np.array([Fc(x) for x in ph]); vcr = np.array([Fc(x-np.pi/8) for x in ph])
print("control (no propagation): sup |F - F_rot| = %.3e" % abs(vc-vcr).max())
