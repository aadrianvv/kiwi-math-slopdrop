"""Ball-arithmetic certificate (python-flint), p = 1, for the all-odd triples with a1+a2+a3 = 1 mod 4, sum <= D, that
certify_triples.py does not reach.  No symmetry: N points in R^d, the N(N-1)/2 equations sum_j |x_g^j-x_h^j| = 1,
as many free variables chosen by pivoted QR, the others fixed; Krawczyk test for an exact solution.
usage: python certify_general.py D [D0]   (sums D0 <= a1+a2+a3 <= D)"""
import sys, itertools, time
import numpy as np, scipy.linalg as sl
from flint import arb, arb_mat, ctx
import certify_triples as ct
ctx.prec = 80

def jac(x, a, I, J):
    N, d = x.shape; A = np.zeros((len(I), N*d)); o = 0; e = np.arange(len(I)); F = -np.ones(len(I))
    for c in a:
        y = x[I, o:o+c]-x[J, o:o+c]; l = np.sqrt((y*y).sum(1)); F += l
        for q in range(c):
            A[e, I*d+o+q] = y[:, q]/l; A[e, J*d+o+q] = -y[:, q]/l
        o += c
    return F, A

def general(a, seed):
    r = np.random.default_rng(seed); d = sum(a); N = d+1
    x = np.hstack([r.normal(size=(N, c)) for c in a])/np.sqrt(2)/3/np.sqrt(d/3)
    I, J = np.triu_indices(N, 1); m = len(I)
    for it in range(40):
        F, A = jac(x, a, I, J)
        if abs(F).max() < 3e-15*np.sqrt(d): break
        s = np.linalg.solve(A@A.T, -F)@A                         # minimum-norm step
        x = x+s.reshape(N, d)*min(1, .5*abs(x).max()/abs(s).max())
    else:
        if abs(F).max() > 1e-13: return False
    _, _, piv = sl.qr(A, mode="economic", pivoting=True); col = np.sort(piv[:m]); C = np.linalg.inv(A[:, col])
    rad = arb(2)**-34; free = np.full(N*d, -1); free[col] = np.arange(m)
    x0 = [[arb(float(v)) for v in row] for row in x]
    X = [[x0[g][q]+(arb(0, rad) if free[g*d+q] >= 0 else 0) for q in range(d)] for g in range(N)]
    sl_ = []; o = 0
    for c in a: sl_.append((o, o+c)); o += c
    F0 = []; JX = arb_mat(m, m)
    for e in range(m):
        g, h = int(I[e]), int(J[e]); f = arb(-1)
        for lo, hi in sl_:
            f += sum(((x0[g][q]-x0[h][q])**2 for q in range(lo, hi)), arb(0)).sqrt()
            y = [X[g][q]-X[h][q] for q in range(lo, hi)]; l = sum((v*v for v in y), arb(0)).sqrt()
            if not l > 0: return False
            for q in range(lo, hi):
                w = None
                for pt, sg in ((g, 1), (h, -1)):
                    k = free[pt*d+q]
                    if k >= 0:
                        if w is None: w = y[q-lo]/l
                        JX[e, int(k)] = w*sg
        F0.append([f])
    Cb = arb_mat([[arb(float(v)) for v in row] for row in C])
    CF = Cb*arb_mat(F0); CJ = Cb*JX
    for i in range(m):
        s = arb(0)
        for k in range(m): s += abs((1 if i == k else 0)-CJ[i, k]).upper()
        if not abs(CF[i, 0])+s*rad < rad: return False
    return True

if __name__ == "__main__":
    D = int(sys.argv[1]); D0 = int(sys.argv[2]) if len(sys.argv) > 2 else 5; ok = []; bad = []
    for d in range(D0+(1-D0) % 4, D+1, 4):
        ct.rng.seed(d)
        for a in itertools.combinations_with_replacement(range(1, d, 2), 3):
            if sum(a) != d or ct.run(a) == "certified": continue
            t = time.time(); r = any(general(a, s) for s in range(5)); (ok if r else bad).append(a)
            print(a, "certified" if r else "FAILED", round(time.time()-t, 1), flush=True)
    print("certified without symmetry:", len(ok), " failed:", bad)
