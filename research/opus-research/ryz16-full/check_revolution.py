"""Floating-point sanity checks (not part of any proof).
K = unit ball cut by al <= z <= be.  Plane x sin(phi) + z cos(phi) = t.
(1) flood fill, on a grid, of the set of (phi,t) whose section is symmetric up to tol, from phi=0:
    for a symmetric K it reaches phi=pi, for a non-symmetric K it must stop earlier (Theorem 1).
(2) the odd, discontinuous example of Section 4: all planes miss the removed cap.
(3) linearisation at the ball for constant t: Legendre values P_k^m(t0), m odd, m>=3."""
import numpy as np
from collections import deque
from scipy.special import lpmv

def allowed(al, be, n=1801, m=2001, tol=2e-3):
    ph = np.linspace(0, np.pi, n)[1:-1, None]; t = np.linspace(-1, 1, m)[None, 1:-1]
    v = t*np.cos(ph); l = np.sqrt(1-t*t)*np.sin(ph)          # vertex and half height of the ball section
    lo, hi = np.maximum(v-l, al), np.minimum(v+l, be)
    return (hi > lo) & (abs((lo+hi)/2 - v) < tol)            # symmetric iff mid height = vertex

def reach(A):
    seen = np.zeros_like(A); q = deque((0, j) for j in np.flatnonzero(A[0]))
    for p in q: seen[p] = True
    while q:
        i, j = q.popleft()
        for a in (-1, 0, 1):
            for b in (-1, 0, 1):
                x, y = i+a, j+b
                if 0 <= x < A.shape[0] and 0 <= y < A.shape[1] and A[x, y] and not seen[x, y]:
                    seen[x, y] = True; q.append((x, y))
    return np.flatnonzero(seen.any(1)).max()/(A.shape[0]-1)

for al, be in [(-.8, .8), (-1, .9), (-.7, .9), (-.5, .8), (-.9, .95), (-.3, .9)]:
    print(f"slab [{al},{be}]  fraction of [0,pi] reached: {reach(allowed(al, be)):.4f}")

alpha, s = .3, .5                                            # cap angle, |t|; needs sin(alpha) < s < 1
rng = np.random.default_rng(1); xi = rng.normal(size=(2000, 3)); xi /= np.linalg.norm(xi, axis=1)[:, None]
u = rng.uniform(np.cos(alpha), 1, 4000); w = rng.uniform(0, 2*np.pi, 4000); r = np.sqrt(1-u*u)
cap = np.c_[r*np.cos(w), r*np.sin(w), u]; T = -s*np.sign(xi[:, 2])
D = xi@cap.T - T[:, None]
print("cap strictly on one side of every plane:", bool(np.all((D > 0).all(1) | (D < 0).all(1))))
for t0 in (.2, .5, .8):
    print("t0", t0, "min over k=3..12 of max_m |P_k^m| (normalised):",
          round(min(max(abs(lpmv(m, k, t0))/np.max(abs(lpmv(m, k, np.linspace(-1, 1, 999)))) for m in range(3, k+1, 2)) for k in range(3, 13)), 4))
