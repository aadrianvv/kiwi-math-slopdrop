"""Floating-point sanity check (NOT part of the proof) of the construction in PROOF.md
on a nonconvex bounded open U in E^3 whose three pairs of 'faces' are saddles:
   U = { |x_i| < 1 + x_{i+1}^2/2 - x_{i+2}^2/2  (i mod 3) }  intersected with (-1.5,1.5)^3.
For e = +-e_i the maximal contact set D of Lemma 2 at the point e is a segment in direction
e_{i+1}; it gives h(w) = -w_{i+2}^2/2.  The construction then predicts
   C = { |x_i| < t - x_{i+2}^2/2 (i mod 3) },
as an intersection of translates of U.  We test membership in the intersection by brute force
over finitely many of the translates, for random x, and compare with the predicted convex C."""
import numpy as np
rng = np.random.default_rng(1)
def inU(P):
    ok = np.all(np.abs(P) < 1.5, axis=-1)
    for i in range(3):
        ok &= np.abs(P[..., i]) < 1 + P[..., (i+1) % 3]**2/2 - P[..., (i+2) % 3]**2/2
    return ok
E = np.eye(3); t = 0.08; eps = 0.16
trans = []                                   # points u: the condition is x+u in U
for i in range(3):
    for sg in (1, -1):
        for r in np.linspace(-.3, .3, 121):
            for th in np.linspace(0, .3, 13):
                trans.append(sg*E[i]*(1-th-t) + r*E[(i+1) % 3])
trans = np.array(trans)
g = np.arange(-1.5, 1.5001, .1)              # sample of the compact set T_eps
G = np.array(np.meshgrid(g, g, g)).reshape(3, -1).T
dirs = rng.normal(size=(300, 3)); dirs /= np.linalg.norm(dirs, axis=1)[:, None]
keep = inU(G)
for d in dirs: keep &= inU(G + eps*d) & inU(G + eps*d/2)
Te = G[keep]
allT = np.vstack([trans, Te])
def member(X):
    out = np.ones(len(X), bool)
    for u in allT:
        idx = np.nonzero(out)[0]
        if len(idx) == 0: break
        out[idx] = inU(X[idx] + u)
    return out
def pred(X):
    ok = np.ones(len(X), bool)
    for i in range(3): ok &= np.abs(X[:, i]) < t - X[:, (i+2) % 3]**2/2
    return ok
for name, half, n in (("global", 3.0, 400000), ("medium", .5, 400000), ("local", .1, 400000)):
    X = rng.uniform(-half, half, size=(n, 3)); m, p = member(X), pred(X)
    # near the boundary the finite sample of translates is not sharp: report depth of disagreement
    bad = m != p
    dep = np.max(np.abs(np.array([np.abs(X[bad, i]) - t + X[bad, (i+2) % 3]**2/2 for i in range(3)])).min(0)) if bad.any() else 0
    print(f"{name}: samples {n}, in intersection {m.sum()}, in predicted convex set {p.sum()}, disagreements {bad.sum()} (max depth {dep:.1e})")
print("translates used:", len(allT), " from erosion:", len(Te))
