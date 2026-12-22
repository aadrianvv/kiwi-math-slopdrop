"""Floating-point sanity checks for PROOF.md (not part of the proof)."""
import numpy as np, mpmath as mp
rng = np.random.default_rng(1)
def lam(z):   # hyperbolic density (curvature -1) of C minus {0,1}
    z = mp.mpc(z); K, K1 = mp.ellipk(z), mp.ellipk(1 - z)
    return float(mp.pi / (4*abs(z*(1-z)) * mp.re(K1*mp.conj(K))))
# known value at -1: 4 pi^2 / Gamma(1/4)^4
assert abs(lam(-1+1e-12j) - float(4*mp.pi**2/mp.gamma(0.25)**4)) < 1e-8
# c0: grid minimum over |zeta| <= sqrt 2
pts = [r*np.exp(1j*t) for r in np.linspace(.02, 2**.5, 40) for t in np.linspace(.011, 2*np.pi+.011, 60)]
c0 = min(lam(z) for z in pts); print("c0 (grid) ~", c0); assert c0 > 0.1
# Section 1/2: width and lattice claim
for n in range(1, 15):
    s, d = 2.0**(-n-3), 4.0**(-n)/16
    assert 2**.5*d < s and abs(s/d - 2*2.0**n) < 1e-9
    r = 1-2.0**-n + s*(1+rng.random(300)); w = r*np.exp(2j*np.pi*rng.random(300))
    a, b = np.floor(w.real/d), np.floor(w.imag/d)
    for i in (0, 1):
        for j in (0, 1):
            v = abs(d*(a+i + 1j*(b+j)))
            assert (v >= 1-2.0**-n).all() and (v <= 1-2.0**(-n-1)).all()
# final contradiction: s_n > (C/alpha) 2^alpha exp(-2 alpha c0 2^n) for large n
for C, al in ((10, .5), (1e6, .5), (1e6, .05)):
    n = next(n for n in range(1, 60) if 2.0**(-n-3) > C/al*2**al*np.exp(-2*al*c0*2.0**n))
    print("C, alpha =", C, al, "-> phi cannot cross ring", n)
# (B) constants
worst = 0
for _ in range(20000):
    x = rng.random()*.5; x = max(x, 1e-6); d = x/4*rng.random()
    z = abs((1-x) + d*np.exp(2j*np.pi*np.linspace(0, 1, 41))); h = -.5*np.log(z)
    worst = max(worst, (h.max() + d*d/4)/h.min())
print("max (M+d^2/4)/m ~", worst); assert worst < 5
# tau: Laplacian -1, zero boundary values, tau <= (d^2-eps^2) l/4
d, e = .1, .003
l = lambda r: np.log(r/e)/np.log(d/e)
tau = lambda r: (d*d-r*r)/4 - (d*d-e*e)*(1-l(r))/4
r = np.linspace(e, d, 4001); k = 1e-5; q = r[200:-200]
assert abs(tau(e)) < 1e-15 and abs(tau(d)) < 1e-15
assert abs((tau(q+k)-2*tau(q)+tau(q-k))/k**2 + (tau(q+k)-tau(q-k))/(2*k*q) + 1).max() < 1e-3
assert (tau(r) <= (d*d-e*e)*l(r)/4 + 1e-15).all()
# disc: T_D <= g_D/2
r = np.linspace(1e-6, 1, 10001); assert ((1-r*r)/4 <= -.5*np.log(r) + 1e-15).all()
print("all checks passed")
