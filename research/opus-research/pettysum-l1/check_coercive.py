"""Floating-point sanity check (evidence only) of 5.2(iii) in PROOF.md: smallest eigenvalue of the operator L on symmetric
zero-diagonal n x n matrices orthogonal to the k-dimensional span C, for random partitions, unweighted (v = 1), P = G = Z_n.
The proof predicts a lower limit >= 1/2 as n -> infinity. (On C itself L is almost 0.)"""
import numpy as np, random
from scipy.sparse.linalg import LinearOperator, eigsh
def run(n, a, rng):
    pairs = [(m, n-m) for m in range(1, (n+1)//2)]; rng.shuffle(pairs); g = np.arange(n); D = (g[:, None]-g) % n
    off = 1-np.eye(n); B = [off/np.sqrt(n)]; q = [1.0]
    for x in a:
        s = [m for _ in range(x//2) for m in pairs.pop()]
        B.append((np.cos(2*np.pi*np.outer(g, s)/n).sum(1)/len(s))[D]*off); q.append(len(s)/n)
    def L(T):
        R = sum(w*(T*b).sum(1)[:, None]*b for w, b in zip(q, B)); return T-.5*(R+R.T)
    C = np.linalg.qr(np.array([b.ravel() for b in B[:-1]]).T)[0]
    small = max(np.linalg.norm(L(c.reshape(n, n))) for c in C.T)
    def op(x):                       # identity shift outside the subspace: everything not symmetric/zero-diagonal/orthogonal to C gets value 5
        T = x.reshape(n, n); S = .5*(T+T.T)*off; y = S.ravel(); y = y-C@(C.T@y); Z = L(y.reshape(n, n)).ravel(); Z = Z-C@(C.T@Z)
        return Z+5*(x.ravel()-y)
    w = eigsh(LinearOperator((n*n, n*n), matvec=op, dtype=float), k=1, which="SA", tol=1e-4, return_eigenvectors=False)
    return w[0], small
rng = random.Random(3)
for n, a in ((21, (6, 6, 8)), (61, (20, 20, 20)), (201, (66, 66, 68)), (401, (130, 134, 136)), (801, (266, 266, 268)), (201, (100, 100)), (401, (100, 100, 100, 100))):
    x, y = run(n, a, rng); print(n, a, "min eigenvalue on C^perp", round(x, 4), "  |L| on C", round(y, 4), flush=True)
