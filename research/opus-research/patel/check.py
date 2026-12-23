"""Symbolic and floating-point checks for PROOF.md (exploration only; nothing in the proof depends on them).
Run: python check.py      (needs numpy, mpmath, sympy; a few minutes)

Notation: b = p-1-2*alpha, A = p+b = 2p-1-2*alpha, w = 1/(1-z).
"""
import numpy as np, sympy as sp
from mpmath import mp, mpf, hyp2f1, exp, pi
mp.dps = 25

def consts(p, al):
    b = p-1-2*al; A = p+b
    return b, A, al*(2*p-2*al-1)/(2*(p-1-al)), -b*A/(A-1), b*A*(p-1)/(A-1)**2

# 1. Exact identities used in the proof.
p, al, w, r = sp.symbols('p alpha w r')
b, A, beta, c, D = consts(p, al)
assert sp.simplify(A/2 + c - beta) == 0
assert sp.simplify(c**2 + (b+1)*c + D) == 0
# q = A w + c + r, z w' = w^2 - w, q^2 + z q' = h q, h = (A+1) w - (b+1)
q = A*w + c + r; h = (A+1)*w - (b+1); z = 1 - 1/w
assert sp.simplify(h - (p + (p-2*al)*z)/(1-z)) == 0
zr = h*q - q**2 - A*(w**2 - w)
assert sp.simplify(sp.expand(zr - (D - r**2 - ((A-1)*w + 2*c + b + 1)*r))) == 0
assert sp.simplify((A-1)/2 + 2*c + b + 1 - al*(1 + 2/(A-1))) == 0
assert sp.simplify((p - A - c) - b/(A-1)) == 0
# Agreement with the value quoted from Kuestner 2007 (zbMATH review, item 4), a'=p, b'=2(p-alpha), c'=p+1:
a1, b1, c1 = p, 2*(p-al), p+1
sigma = 1 + (c1-b1)*(c1-a1)/(a1+b1-c1-1) + (c1-a1-b1)/2
assert sp.simplify(p - 1 + sigma - beta) == 0
print("exact identities: ok")

# 2. The extremal quotient q on the unit circle.
def qf(z, p, a): return p/((1-z)*hyp2f1(1, p+1-a, p+1, z))
worst = mpf(10); worstr = mpf(10); n = 0; ends = mpf(0)
for pp in ['1.2', '1.7', '2', '2.5', '3', '4', '5', '7', '10', '20', '40']:
    for s in ['0.02', '0.1', '0.3', '0.5', '0.7', '0.9', '0.98']:
        P = mpf(pp); al_ = (P-1)/2*mpf(s); b_, A_, be, c_, D_ = consts(P, al_)
        for t in [mpf(j)/60 for j in range(1, 61)] + [mpf('1e-3'), mpf('1e-5')]:
            zz = exp(1j*pi*t); v = qf(zz, P, 2*(P-al_))
            worst = min(worst, v.real - be); worstr = min(worstr, (v - A_/(1-zz) - c_).real)
        if P >= 2: ends = max(ends, abs(v.real-be))
        n += 1
print(n, "pairs (p,alpha): min(Re q - beta) =", mp.nstr(worst, 3), "; min Re r =", mp.nstr(worstr, 3),
      "; max |Re q - beta| at theta = 1e-5*pi (p>=2):", mp.nstr(ends, 3))

# 3. Random members of K_p(alpha): f' = p z^{p-1} prod (1-x_j z)^{-2(p-alpha) l_j}.
#    1/P(z) = f/(z f') = int_0^1 t^{p-1} g(tz)/g(z) dt  (Gauss-Legendre).
rng = np.random.default_rng(1)
xg, wg = np.polynomial.legendre.leggauss(400); tt = (xg+1)/2; wt = wg/2
low = 1e9; cnt = 0
for trial in range(4000):
    P = int(rng.integers(2, 9)); al_ = rng.uniform(0.02, 0.98)*(P-1)/2; be = consts(P, al_)[2]
    k = int(rng.integers(1, 6)); l = rng.dirichlet(np.ones(k)*rng.choice([.2, 1, 5]))
    x = np.exp(2j*np.pi*rng.uniform(0, 1, k)*rng.choice([.05, .3, 1]))
    R = rng.choice([.5, .9, .97]); zz = R*np.exp(2j*np.pi*np.arange(120)/120)
    lg = lambda u: -2*(P-al_)*sum(l[j]*np.log(1-x[j]*u) for j in range(k))
    F = np.exp(lg(np.outer(tt, zz)) - lg(zz)[None, :])*(tt**(P-1))[:, None]
    low = min(low, ((1/(wt@F)).real - be).min()); cnt += 1
print(cnt, "random members: min over samples of Re(zf'/f) - beta =", "%.4f" % low)
