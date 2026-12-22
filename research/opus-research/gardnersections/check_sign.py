"""Floating-point sanity check (EVIDENCE ONLY, not part of the proof) for PROOF.md, all n >= 4, i = 1, mode m = 4.

Part A  checks Lemma 6.1: u k = k*e, u^2 k = k*(gamma - e), (1+w)e + e*e = gamma.
Part B  computes the 2x2 determinant D_theta straight from the geometric kernel (principal curvatures of the
        sections), without the normal form of Section 5, and compares it with the predicted leading term (7.8).
Usage: python check_sign.py [n ...]
"""
import sys
import numpy as np
from numpy.polynomial import chebyshev as Ch

def gl(m):
    x, w = np.polynomial.legendre.leggauss(m); return (x+1)/2, w/2

def P4(C2, n): return ((n+1)*(n+3)*C2**2 - 6*(n+1)*C2 + 3)/(n*(n-2))

# ---------- the bump g: g'' = W even, compactly supported, int W = 0 ----------
def bump(x): 
    o = np.zeros_like(x); i = np.abs(x) < 1; o[i] = np.exp(1-1/(1-x[i]**2)); return o
LZ = 2.4
def W(z): return 0.5*(bump(z/0.8) - 0.5*bump((np.abs(z)-1.6)/0.8))
_C = None
def setup_g():
    """g' and g by integration from the right end (g = 0 for |z| >= LZ)."""
    global _C
    x = (1-np.cos(np.pi*np.arange(201)/200))/2*LZ
    c = Ch.chebfit(2*x/LZ-1, W(x), 160)
    g1 = Ch.chebint(c)*1.0; g1 = g1*(LZ/2); g1[0] -= Ch.chebval(1, g1)
    g0 = Ch.chebint(g1)*(LZ/2); g0[0] -= Ch.chebval(1, g0)
    _C = (g0, g1)
    return Ch.chebval(-1, g1)          # = -int_0^LZ W, must vanish
def g_all(z):
    a = np.abs(z); i = a < LZ; x = 2*np.minimum(a, LZ)/LZ-1
    return np.where(i, Ch.chebval(x, _C[0]), 0), np.where(i, Ch.chebval(x, _C[1])*np.sign(z), 0), W(z)

class Body:
    def __init__(s, a, th): s.a, s.th = a, th
    def prof(s, z):
        a, th = s.a, s.th; q = np.sqrt(1-z*z/a**2); g, g1, g2 = g_all(z)
        return q-th*g/a**2, -z/(a*a*q)-th*g1/a**2, -1/(a*a*q**3)-th*g2/a**2
    def z_of_eta(s, eta):           # z/r = sqrt(eta)
        e = np.sqrt(eta); z = e/np.sqrt(1+eta/s.a**2)
        for _ in range(12):
            r, r1, _r = s.prof(z); z = z-(z-e*r)/(1-e*r1)
        return z

def kern(n, b, sig2, z):            # kernel for a horizontal variation delta r, density dz
    r, r1, r2 = b.prof(z); R2 = np.maximum(r*r-sig2*z*z, 1e-300)
    Q = R2+(r*r1-sig2*z)**2/(1+sig2)
    k2 = Q**-.5; k1 = (sig2*(r-z*r1)**2-r*r2*R2)/((1+sig2)*Q**1.5)
    return np.sqrt(1+sig2)*r*R2**((n-4)/2)*k1*k2**(n-3)*P4(np.minimum(sig2*z*z/r**2, 1), n)

def rule(zeta, m):                  # nodes eta in (0,zeta) and weights for d eta; graded at both ends
    p, w = gl(m); q = np.sin(np.pi*p/2); dq = np.pi/2*np.cos(np.pi*p/2)*w; L = np.log1p(zeta)
    u = np.expm1(L*q*q); eta = zeta-u
    small = 1-q*q                   # accurate eta near 0
    eta = np.where(eta < 1e-3*zeta, (1+zeta)*(-np.expm1(-L*np.cos(np.pi*p/2)**2)), eta)
    return eta, L*2*q*(1+u)*dq

def nullspace(n, b, L, m, star):
    a = b.a; S = np.log1p(a*a); co = lambda e: 2*np.log1p(e)/S-1
    nod = np.expm1(S*(1+np.cos(np.pi*(np.arange(L+1)+.5)/(L+1)))/2)
    M = []
    for ze in nod:
        eta, w = rule(ze, m)
        if star:                    # eta = a^4 sigma^2 , point with z^2/r^2 = a^4/ze > a^2 (ellipsoid)
            zz = b.z_of_eta(np.array([a**4/ze]))[0]; k = kern(n, b, eta/a**4, np.full_like(eta, zz))
        else:
            zz = b.z_of_eta(eta); k = kern(n, b, 1/ze, zz)*dz_deta(b, eta, zz)*2*np.sqrt(eta)
        k = k*w/np.sqrt(eta); M.append(k@Ch.chebvander(co(eta), L)/np.abs(k).sum())
    U, s, V = np.linalg.svd(np.array(M)); N = V[-2:].T
    T = np.zeros((2, L+1))
    for j in range(L+1):
        e = np.zeros(L+1); e[j] = 1
        T[0, j] = Ch.chebval(-1., e); T[1, j] = Ch.chebval(-1., Ch.chebder(e))*2/S if j else 0
    return N@np.linalg.inv(T@N), co, s[-3:]

def dz_deta(b, eta, z):
    r, r1, _ = b.prof(z); return r*r/((r-z*r1)*2*np.sqrt(eta))

def Ddirect(n, a, th, L=34, m=220):
    b = Body(a, th); b0 = Body(a, 0.)
    N, co, s1 = nullspace(n, b, L, m, False); Ns, _, s2 = nullspace(n, b0, L, m, True)
    eta, w = rule(a*a, m); xi, v = rule(a*a, m); z = b.z_of_eta(eta)
    F = (Ch.chebvander(co(eta), L)@N)*(w*dz_deta(b, eta, z))[:, None]
    G = (Ch.chebvander(co(xi), L)@Ns)*(v/(2*np.sqrt(xi)))[:, None]
    K = kern(n, b, xi[:, None]/a**4, z[None, :])
    return np.linalg.det(G.T@K@F)*a**4, s1, s2     # K = O(a^-2)

# ---------- model solutions from (S), eps = 0 ----------
def model(n, Y=4000., N=6000):
    """Taylor-normalised model solutions h = y^{-1/2} * c(y): c=(1,0),(0,1) to first order; uses the same null-space code
    with the pure cylinder kernel k(u) P_4."""
    ga = (n-2)/2; L = 40; S = np.log1p(Y); co = lambda e: 2*np.log1p(e)/S-1
    nod = np.expm1(S*(1+np.cos(np.pi*(np.arange(L+1)+.5)/(L+1)))/2); M = []
    for ze in nod:
        y, w = rule(ze, 260); u = ze-y
        k = u**(ga-1)*(1+u)**(-ga-1)*P4(y/ze, n)*w/np.sqrt(y); M.append(k@Ch.chebvander(co(y), L)/np.abs(k).sum())
    U, s, V = np.linalg.svd(np.array(M)); Nn = V[-2:].T
    T = np.zeros((2, L+1))
    for j in range(L+1):
        e = np.zeros(L+1); e[j] = 1
        T[0, j] = Ch.chebval(-1., e); T[1, j] = Ch.chebval(-1., Ch.chebder(e))*2/S if j else 0
    B = Nn@np.linalg.inv(T@Nn)
    y, w = rule(Y, 2000); H = (Ch.chebvander(co(y), L)@B)/np.sqrt(y)[:, None]
    I = w@H; I = I+Y*H[np.argmax(y)]*1.0       # tail of a y^-2 function
    G = (w*W(np.sqrt(y)))@H
    comb = I[0]*H[:, 1]-I[1]*H[:, 0]; M1 = (w*y)@comb
    return I, G, M1, y, comb

def partA(n):
    ga = (n-2)/2; h = .01; x = np.arange(0, 20+h/2, h); e = np.zeros_like(x); e[0] = ga
    for j in range(1, len(x)):                  # (1+w)e + e*e = gamma, trapezoidal rule
        c = h*(e[1:j]@e[j-1:0:-1]); e[j] = (ga-c)/(1+x[j]+h*e[0])
    k = np.where(x > 0, x, 1e-300)**(ga-1)*(1+x)**(-ga-1)
    if ga > 1: k[0] = 0
    conv = lambda f, j: h*(k[:j+1]@f[j::-1]-.5*(k[0]*f[j]+k[j]*f[0]))
    j = 1500; return conv(e, j)/(x[j]*k[j])-1, conv(ga-e, j)/(x[j]**2*k[j])-1, (e*(1+x)).max()

if __name__ == "__main__":
    print("int W =", setup_g(), " max|W| =", np.abs(W(np.linspace(0, 3, 3001))).max())
    for n in (map(int, sys.argv[1:]) if len(sys.argv) > 1 else (4, 5, 6, 7)):
        print("n =", n, "part A (relative errors, sup (1+w)|e|):", ["%.1e" % v for v in partA(n)[:2]], "%.3f" % partA(n)[2])
        I, G, M1, _, _ = model(n); ka = 3/(n*(n-2))
        lead = -ka**2*M1*(I[0]*G[1]-I[1]*G[0])/16   # 1/16: densities dz = d eta/(2 sqrt eta) in Part B
        print("  model: I", I, "G", G, "predicted lim a^2 D_theta/theta =", lead)
        for a in (20., 40., 80.):
            out = [Ddirect(n, a, th) for th in (-1., -.5, 0., .5, 1.)]
            print("  a=%g  a^2 D_theta, theta=-1,-.5,0,.5,1:" % a, ["%+.4e" % (o[0]*a*a) for o in out], "sing.val.", ["%.0e" % v for v in out[-1][1]])
