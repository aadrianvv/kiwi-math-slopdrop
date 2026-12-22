"""Floating-point sanity checks for PROOF.md (not part of the proof)."""
import math
import numpy as np
from scipy.sparse import lil_matrix, csr_matrix
from scipy.sparse.linalg import spsolve
rng = np.random.default_rng(1)

# constants
beta = 1/math.log(1/0.55)
assert beta < 1.673 and beta*math.log(7/6) < 0.26 and 2/0.0975 < 21
assert math.sqrt(2/math.pi) < 0.8 and 1.25/64 > 0.0195 and 0.0195*math.log(2) > 0.0135
assert 4/73400 <= math.pi/57600 and 1600*36 == 57600
print("constants ok")

# Lemma 2: c=0, rho=1, G∩B = disjoint small discs of total area <= pi/1600
worst = [0, 0, 9]
for trial in range(300):
    m = rng.integers(1, 40)
    c = []; r0 = math.sqrt(1/1600/m)
    centre = rng.uniform(0, 1-r0)*np.exp(2j*np.pi*rng.random())
    while len(c) < m:
        z = (centre+rng.normal(size=2)@[1, 1j]*rng.choice([.03, .3])) if trial % 2 else rng.uniform(-1, 1)+1j*rng.uniform(-1, 1)
        if abs(z) < 1-r0 and all(abs(z-w) > 2*r0 for w in c): c.append(z)
        elif rng.random() < .001: break
    c = np.array(c)
    def disc(z, a, r):
        d = z-a; far = np.abs(d) >= r
        return np.where(far, r*r/np.where(far, d, 1), np.conj(d))
    # evaluate on the plane, including points in G (small discs) where the error is largest
    z = np.concatenate([(c[:, None]+r0*np.sqrt(rng.random(200))*np.exp(2j*np.pi*rng.random(200))).ravel(),
                        rng.uniform(.95, 1, 3000)*np.exp(2j*np.pi*rng.random(3000)),
                        rng.uniform(0, 4, 6000)*np.exp(2j*np.pi*rng.random(6000))])
    f = np.abs(disc(z, 0, 1)-sum(disc(z, a, r0) for a in c)); d = np.abs(z)
    worst = [max(worst[0], f.max()), max(worst[1], f[d >= 2].max()), min(worst[2], f[(d >= .95) & (d <= 1)].min())]
assert worst[0] <= 1.05 and worst[1] <= .55 and worst[2] >= .90
print("Lemma 2 bounds (max, max far, min ring):", worst)

# Lemma 1: finite differences, G = random corridors/obstacles in a disc of radius R'=1, r=0.3
def lemma1(kind, n=201):
    x = np.linspace(-1, 1, n); X, Y = np.meshgrid(x, x); Rr = np.hypot(X, Y)
    if kind[0] == 'corridor': G = (np.abs(Y) < kind[1]) | (Rr < .3)
    else:
        G = np.ones((n, n), bool)
        for _ in range(kind[1]):
            a, b = rng.uniform(-1, 1, 2); G &= np.hypot(X-a, Y-b) > .06
        G |= Rr < .1
    area = G[(Rr > .3) & (Rr < 1)].mean()*math.pi*(1-.09)
    idx = -np.ones((n, n), int); inn = G & (Rr < 1-2/n); idx[inn] = np.arange(inn.sum())
    I, J = np.nonzero(inn); A = lil_matrix((len(I), len(I))); b = np.zeros(len(I))
    for k, (i, j) in enumerate(zip(I, J)):
        A[k, k] = 4
        for u, v in ((i+1, j), (i-1, j), (i, j+1), (i, j-1)):
            if idx[u, v] >= 0: A[k, idx[u, v]] = -1
            elif Rr[u, v] >= 1-2/n and G[u, v]: b[k] += 1
    h = spsolve(csr_matrix(A), b); p = h[(Rr[inn] < .02)].max()
    return p, 4*2**(-.7/math.sqrt(2*area/math.pi))
for kind in [('corridor', .1), ('corridor', .05), ('corridor', .03), ('obst', 100), ('obst', 200), ('obst', 400)]:
    p, bd = lemma1(kind); print("Lemma 1", kind, "p=%.2e bound=%.2e" % (p, bd)); assert p <= bd

# Step 2(c): logs of the left side, for a very large C1
for logC1 in (5, 50, 500):
    S = next(10**e for e in range(5, 40) if 0.0268*math.sqrt(10**e) > 2*(math.log(288*256)+logC1+3*math.log(10**e)))
    for n in range(1, 60):
        assert math.log(288)+logC1+3*math.log(S)+n*math.log(256)-.0067*4**n*math.sqrt(S) <= 0
    print("induction closes for log C1 =", logC1, "at S =", S)
print("all checks passed")
