"""Ball-arithmetic certificates (python-flint) for p = 1 and three summands, with the construction of PROOF.md.
For each triple a1 <= a2 <= a3 with a1+a2+a3 <= D and an admissible group it proves that the weight system
   sum_j sqrt(A_j(g)) = 1  (g != 0),  A_j(g) = sum_{m in S_j} t_m (1 - chi_m(g))
has an exact solution t > 0 (Krawczyk test), and that the extra point / extra pair of points can be added.
usage: python certify_triples.py D"""
import sys, itertools, random
import numpy as np
from flint import arb, arb_mat, ctx
ctx.prec = 128
rng = random.Random(7)

def group(n, four):            # elements, classes {m,-m} of nonzero characters, integer pairing <m,g> mod n
    if not four:
        el = [(0, x) for x in range(n)]; neg = lambda m: (0, -m[1] % n); pair = lambda m, g: m[1]*g[1] % n
    else:                      # Z_2 x Z_{n/2}, n = 0 mod 4 : three real characters
        h = n//2; el = [(e, x) for e in range(2) for x in range(h)]
        neg = lambda m: (m[0], -m[1] % h); pair = lambda m, g: (m[0]*g[0]*h+2*m[1]*g[1]) % n
    cl = sorted({min(m, neg(m)) for m in el if m != (0, 0)})
    return cl, neg, pair

def attempt(n, b, four):
    cl, neg, pair = group(n, four)
    real = [m for m in cl if neg(m) == m]; cx = [m for m in cl if neg(m) != m]
    rng.shuffle(cx); rng.shuffle(real); S = []
    for x in b:
        s = [real.pop()] if x % 2 else []
        S.append((s, x))
    while real: S[-1][0].extend([real.pop(), real.pop()])
    T = []
    for s, x in S:
        while sum(1 if neg(m) == m else 2 for m in s) < x: s.append(cx.pop())
        T.append(s)
    assert not cx
    idx = {m: i for i, m in enumerate(cl)}; r = len(cl)
    lab = np.zeros(r, int); mult = np.zeros(r)
    for j, s in enumerate(T):
        for m in s: lab[idx[m]] = j
    for m in cl: mult[idx[m]] = 1 if neg(m) == m else 2
    P = np.array([[pair(m, g) for m in cl] for g in cl])
    W = mult*(1-np.cos(2*np.pi*P/n)); W[P == 0] = 0
    k = len(b); M = [(lab == j) for j in range(k)]
    # floating point: damped fixed point, then Newton
    t = np.ones(r)
    for j in range(k):
        if M[j].any(): t[M[j]] = b[j]/n**2
    for it in range(60):
        A = np.array([W[:, M[j]]@t[M[j]] for j in range(k)]); R = np.sqrt(A)
        F = R.sum(0)-1; J = np.zeros((r, r))
        for j in range(k):
            for i in range(r):
                if A[j, i] > 0: J[i, M[j]] += W[i, M[j]]*.5/R[j, i]
        try: st = np.linalg.solve(J, F)
        except np.linalg.LinAlgError: return None
        lam = 1.0
        while (t-lam*st).min() <= 0 and lam > 1e-6: lam /= 2
        t = t-lam*st*(1 if lam == 1 else .9)
        if abs(st).max() < 1e-15: break
    if t.min() <= 0 or abs(st).max() > 1e-12: return None
    # rigorous part
    C = np.linalg.inv(J)
    if not np.isfinite(C).all(): return None
    rad = arb(2)**-36
    pi = arb.pi()
    Wb = [[arb(int(mult[c]))*(1-(2*pi*int(P[i, c])/n).cos()) if P[i, c] else arb(0) for c in range(r)] for i in range(r)]
    def FJ(x, jac):
        F = []; J = []
        for i in range(r):
            f = arb(-1); row = [arb(0)]*r
            for j in range(k):
                ids = [c for c in range(r) if lab[c] == j and P[i, c]]
                if not ids: continue
                a = sum((Wb[i][c]*x[c] for c in ids), arb(0)); s = a.sqrt(); f += s
                if jac:
                    for c in ids: row[c] = Wb[i][c]/(2*s)
            F.append(f); J.append(row)
        return F, J
    x0 = [arb(float(v)) for v in t]; X = [v+arb(0, rad) for v in x0]
    F0, _ = FJ(x0, False); _, JX = FJ(X, True)
    Cb = arb_mat([[arb(float(v)) for v in row] for row in C])
    CF = Cb*arb_mat([[v] for v in F0]); CJ = Cb*arb_mat(JX)
    for i in range(r):
        d = -CF[i, 0]
        for c in range(r): d += ((1 if c == i else 0)-CJ[i, c])*arb(0, rad)
        if not (abs(d) < rad and X[i] > 0): return None
    R2 = [sum((arb(int(mult[c]))*X[c] for c in range(r) if lab[c] == j), arb(0))/2 for j in range(k)]
    return R2, t.min()*n**2

def run(a):
    N = sum(a)+1; odd = [i for i in range(3) if a[i] % 2]; b = list(a); mode = ""
    if len(odd) == 2: b[odd[-1]] -= 1; n = N-1; four = False; mode = "point"
    elif len(odd) <= 1: n = N; four = False
    elif N % 4 == 0: n = N; four = True
    else:
        n = N-2; four = True; mode = "pair"; b[2] -= 2
        if b[2] < 1: return "no group"
    out = "not found"
    for tr in range(30):
        res = attempt(n, b, four)
        if res is None: continue
        R2 = res[0]; R = [x.sqrt() if x > 0 else arb(0) for x in R2]
        if mode == "point" and not (sum(R, arb(0)) < 1): continue
        if mode == "pair" and not (R[0]+R[1]+(R2[2]+arb(1)/4).sqrt() < 1): out = "pair does not fit"; continue
        return "certified"
    return out

if __name__ == "__main__":
    D = int(sys.argv[1]); cnt = {}
    rest = []
    for a in itertools.combinations_with_replacement(range(1, D), 3):
        if sum(a) > D: continue
        r = run(a); cnt[r] = cnt.get(r, 0)+1
        if r != "certified": rest.append((a, r))
        if a in ((1, 1, 1), (1, 1, 2), (2, 2, 2), (1, 2, 3)): print(a, r, flush=True)
    print(cnt); print(rest)
