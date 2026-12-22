"""Numerical sanity checks (floating point, not part of the proof) for PROOF.md.

1. Bounded discrepancy: S(J) - J|K| for the folded count n(z + j alpha), for
   paired bodies (hexagon; 24-cell plus a segment; the 7-dimensional shared-axis
   body) and, as a control, a triangle, which is not paired.
2. Extreme Gram eigenvalues of finite sections of E(Lambda_omega) on the hexagon and
   of the dual sequences on the interval I. They must stay away from 0.
"""
import itertools, math
import numpy as np
rng = np.random.default_rng(1)
rt2 = math.sqrt(2.0)

def discrepancy(inside, reps, alpha, vol, J, latt):
    """max - min over 0<=j<=J of S(j) - j vol, for a random start z."""
    d = len(alpha)
    z = rng.random(d) * latt
    out, s, lo, hi = [], 0.0, 0.0, 0.0
    for j in range(J):
        y = np.mod(z + j * alpha, latt)
        s += inside(y + reps).sum() - vol
        lo, hi = min(lo, s), max(hi, s)
        if j + 1 in (J // 100, J // 10, J):
            out.append(round(float(hi - lo), 3))
    return out

def reps(ranges, latt):
    return np.array(list(itertools.product(*[range(-r, r + 1) for r in ranges])), float) * latt

# --- hexagon with generators (sqrt2,0),(0,1),(1,1); Gamma = Z^2 + Z(sqrt2,0)
gens = np.array([[rt2, 0], [0, 1], [1, 1]])
def zonogon(gens):
    N = np.stack([-gens[:, 1], gens[:, 0]], 1)
    H = 0.5 * np.abs(N @ gens.T).sum(1)
    return lambda x: (np.abs(x @ N.T) < H).all(1)
hexa = zonogon(gens)
volhex = sum(abs(np.linalg.det(gens[[i, j]])) for i, j in ((0, 1), (0, 2), (1, 2)))
one2 = np.ones(2)
R2 = reps((4, 3), one2)
print("hexagon      ", [discrepancy(hexa, R2, np.array([rt2, 0]), volhex, 20000, one2) for _ in range(3)])

tri = lambda x: (x[:, 0] > 0) & (x[:, 1] > 0) & (x[:, 0] / rt2 + x[:, 1] / 1.3 < 1)
print("triangle ctrl", [discrepancy(tri, R2, np.array([rt2, 0]), rt2 * 1.3 / 2, 20000, one2) for _ in range(3)])

# --- 24-cell {|x_i|+|x_j|<=1} plus the segment sqrt2*[-1/2,1/2] e_1, alpha = sqrt2 e_1
def cell24seg(x):
    r = np.sort(np.abs(x[:, 1:]), axis=1)
    ok = (r[:, 2] + r[:, 1] < 1)
    lim = 1 - r[:, 2]
    return ok & (np.abs(x[:, 0]) < lim + rt2 / 2)
one4 = np.ones(4)
# the 24-cell and its shadow along e_1 both have volume 2
vol4 = 2 + rt2 * 2
R4 = reps((3, 2, 2, 2), one4)
print("24-cell + seg", [discrepancy(cell24seg, R4, np.array([rt2, 0, 0, 0]), vol4, 20000, one4) for _ in range(3)])

# --- shared-axis body in R^7 with irrational tau; lattice Z^3 x (Z/4)^3 x Z, alpha=(0,...,0,tau/4)
tau = 1 / rt2
def shared(p):
    x, y, t = np.abs(p[:, :3]), np.abs(p[:, 3:6]), np.abs(p[:, 6])
    sx, sy = np.sort(x, 1), np.sort(y, 1)
    h = 1 - sx[:, 2]
    k = np.minimum(np.minimum(.75, 1 - sy[:, 2]), 1.5 - sy.sum(1))
    return (sx[:, 2] + sx[:, 1] < 1) & (sy[:, 2] + sy[:, 1] < 1) & (sy[:, 2] < .75) & (t < h + tau * k)
lat7 = np.array([1, 1, 1, .25, .25, .25, 1])
al7 = np.array([0, 0, 0, 0, 0, 0, tau / 4])
X = reps((1, 1, 1, 4, 4, 4, 2), lat7)
def disc_1d(J):
    # rows: fixed horizontal position, vertical interval |t|<L; count points t0+j a+Z in it
    z = rng.random(7) * lat7
    P = z + X[X[:, 6] == 0]
    x, y = np.abs(P[:, :3]), np.abs(P[:, 3:6])
    sx, sy = np.sort(x, 1), np.sort(y, 1)
    ok = (sx[:, 2] + sx[:, 1] < 1) & (sy[:, 2] + sy[:, 1] < 1) & (sy[:, 2] < .75)
    L = (1 - sx[:, 2] + tau * np.minimum(np.minimum(.75, 1 - sy[:, 2]), 1.5 - sy.sum(1)))[ok]
    t = z[6] + np.arange(J) * al7[6]
    n = sum(np.floor(t + l) - np.floor(t - l) for l in L)
    m = 2 * L.sum()                       # slice volume, must be the same for every z
    s = np.concatenate([[0], np.cumsum(n - m)])
    return [round(float(m), 9)] + [round(float(np.ptp(s[:q + 1])), 3) for q in (J // 100, J // 10, J)]
print("shared axis 7d (slice volume, then ranges)", [disc_1d(200000) for _ in range(3)])

# --- Riesz constants
beta = np.array([0.23, 0.061])
def ft_zonogon(xi):
    # Fourier transform of the hexagon by splitting it into edges triangles from the centre
    H = [(-1, -1, -1), (1, -1, -1), (1, -1, 1), (1, 1, 1), (-1, 1, 1), (-1, 1, -1)]
    V = np.array([0.5 * (np.array(s) @ gens) for s in H])
    c = V - V.mean(0); order = np.argsort(np.arctan2(c[:, 1], c[:, 0])); V = V[order]
    out = np.zeros(len(xi), complex)
    q2 = (xi ** 2).sum(1); small = q2 < 1e-18
    q2 = np.where(small, 1, q2)
    for a, b in zip(V, np.roll(V, -1, 0)):
        e = b - a; nrm = np.array([e[1], -e[0]])
        out += (xi @ nrm) * np.exp(-2j * np.pi * (xi @ ((a + b) / 2))) * np.sinc(xi @ e)
    out *= 1j / (2 * np.pi * q2)
    return np.where(small, volhex, out)
for M in (4, 6, 8):
    om = 0.37
    pts = []
    for m in itertools.product(range(-M, M + 1), repeat=2):
        t0 = (om - rt2 * m[0]) % 1.0
        for i in range(5):
            if t0 + i < volhex:
                pts.append(np.array(m) - beta * (t0 + i))
    pts = np.array(pts)
    D = (pts[:, None, :] - pts[None, :, :]).reshape(-1, 2)
    G = ft_zonogon(D).reshape(len(pts), len(pts))
    w = np.linalg.eigvalsh((G + G.conj().T) / 2)
    print("Lambda_omega section", M, len(pts), "eig min/max %.3e %.3f" % (w[0], w[-1]))
for J in (20, 60, 180):
    worst = 9
    for _ in range(4):
        z = rng.random(2); s = []
        for j in range(J):
            y = np.mod(z + j * np.array([rt2, 0]), 1) + R2
            s += [j + beta @ x for x in y[hexa(y)]]
        s = np.array(s); d = s[:, None] - s[None, :]
        G = volhex * np.sinc(volhex * d)
        worst = min(worst, np.linalg.eigvalsh(G)[0])
    print("dual section", J, "min eig %.3e" % worst)
