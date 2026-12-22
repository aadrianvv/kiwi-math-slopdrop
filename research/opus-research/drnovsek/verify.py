"""Sanity checks for PROOF.md.  Needs python-flint.  Usage: python verify.py
Part 1 is exact rational arithmetic; parts 2 and 3 are ball arithmetic at 400 bits."""
import random
from fractions import Fraction as Fr
from flint import arb, arb_mat, ctx
ctx.prec = 400

# ---------- Part 1: the block identity of the doubling lemma, exactly over Q ----------
def mul(X, Y):
    n, m, r = len(X), len(Y), len(Y[0])
    return [[sum((X[i][k]*Y[k][j] for k in range(m)), Fr(0)) for j in range(r)] for i in range(n)]
def lin(a, X, b, Y): return [[a*x+b*z for x, z in zip(p, q)] for p, q in zip(X, Y)]
def com(X, Y): return lin(1, mul(X, Y), -1, mul(Y, X))
def eye(n, c=1): return [[Fr(c) if i == j else Fr(0) for j in range(n)] for i in range(n)]

def part1(n, seed):
    rnd = random.Random(seed); q = lambda lo=1: Fr(rnd.randint(lo, 9), rnd.randint(1, 9))
    s, kap = Fr(40), q()
    w = [q() for _ in range(2*n-1)]
    h = [[Fr(0)]*n for _ in range(n)]
    for i in range(n):
        h[i][i] = Fr(i+1, 3)
        for j in range(i+1, n): h[i][j] = q(0)
    P = mul(h, lin(1, eye(n, s), -1, h))            # h(s-h) = P
    # solve [P,Q] = C1 (signs of Q are irrelevant for this identity check)
    C1 = [[w[2*i]*w[2*i+1] if j == i+1 else Fr(0) for j in range(n)] for i in range(n)]
    Q = [[Fr(0)]*n for _ in range(n)]
    for i in range(n): Q[i][i] = q()
    for d in range(1, n):
        for i in range(n-d):
            j = i+d
            r = sum(P[i][k]*Q[k][j] for k in range(i+1, j+1)) - sum(Q[i][k]*P[k][j] for k in range(i, j))
            Q[i][j] = (C1[i][j]-r)/(P[i][i]-P[j][j])
    assert com(P, Q) == C1
    T = lin(1, Q, kap, P); y = [w[2*i] for i in range(n)]
    con = lambda X: [[X[i][j]*y[j]/y[i] for j in range(n)] for i in range(n)]
    hT = com(h, T)
    N = 2*n; A = [[Fr(0)]*N for _ in range(N)]; B = [[Fr(0)]*N for _ in range(N)]
    a = lin(1, eye(n), 1, T); d_ = con(T); hh = con(h); e = lin(1, eye(n, s), -1, h)
    for i in range(n):
        for j in range(n):
            A[2*i][2*j] = a[i][j]; A[2*i+1][2*j] = hT[i][j]/y[i]; A[2*i+1][2*j+1] = d_[i][j]
            B[2*i][2*j] = e[i][j]; B[2*i+1][2*j+1] = hh[i][j]
        B[2*i][2*i+1] = y[i]
    C = [[w[i] if j == i+1 else Fr(0) for j in range(N)] for i in range(N)]
    assert com(A, B) == C
    B2 = lin(1, B, Fr(2, 7), mul(A, mul(A, A)))
    assert com(A, B2) == C
for n in (1, 2, 3, 5, 7):
    for seed in range(4): part1(n, seed)
print("part 1: exact block identity OK")

# ---------- Part 2: the recursion, in ball arithmetic ----------
PHI, S = 576, 96
def zeros(n, m=None): return arb_mat(n, m or n)
def ident(n):
    M = zeros(n)
    for i in range(n): M[i, i] = arb(1)
    return M
def smul(c, M):
    return arb_mat(M.nrows(), M.ncols(), [arb(c)*x for x in M.entries()])
def sqrt_upper(M):                     # principal square root of an upper triangular matrix
    n = M.nrows(); R = zeros(n)
    for j in range(n):
        R[j, j] = M[j, j].sqrt()
        for i in range(j-1, -1, -1):
            t = M[i, j]
            for k in range(i+1, j): t -= R[i, k]*R[k, j]
            R[i, j] = t/(R[i, i]+R[j, j])
    return R
def hfun(X):                           # h(X) = (S - sqrt(S^2-4X))/2
    n = X.nrows()
    return smul(arb(1)/2, smul(S, ident(n)) - sqrt_upper(smul(S*S, ident(n)) - smul(4, X)))
def solve(w):
    """weights w (nonincreasing, in (0,1]) -> A,B of size len(w)+1"""
    n = len(w)+1
    if n == 1: return zeros(1), zeros(1)
    if n % 2:
        A, B = solve(w+[w[-1]])
        cut = lambda M: arb_mat(n, n, [M[i, j] for i in range(n) for j in range(n)])
        return cut(A), cut(B)
    m = n//2
    A1, B1 = solve([w[2*i]*w[2*i+1] for i in range(m-1)])
    P, Q = smul(152, A1), smul(arb(1)/152, B1)
    h = hfun(P); T = Q + smul(arb(1)/PHI, P); hT = h*T - T*h
    A, B = zeros(n), zeros(n)
    for i in range(m):
        for j in range(i, m):
            r = w[2*j]/w[2*i]
            A[2*i, 2*j] = T[i, j] + (1 if i == j else 0)
            A[2*i+1, 2*j+1] = T[i, j]*r
            if j > i: A[2*i+1, 2*j] = hT[i, j]/w[2*i]
            B[2*i, 2*j] = (S if i == j else 0) - h[i, j]
            B[2*i+1, 2*j+1] = h[i, j]*r
        B[2*i, 2*i+1] = w[2*i]
    return A, B + hfun(smul(PHI, A))
def check(A, B, w, name):
    n = A.nrows(); F = A*B - B*A; err = 0; lo = 0
    for i in range(n):
        for j in range(n):
            err = max(err, float(abs(F[i, j] - (w[i] if j == i+1 else 0)).upper()))
            lo = min(lo, float(A[i, j].lower()), float(B[i, j].lower()))
    def schur(M):                      # sqrt(max row sum * max column sum) >= l^2 norm
        r = max(float(sum((abs(M[i, j]) for j in range(n)), arb(0)).upper()) for i in range(n))
        c = max(float(sum((abs(M[i, j]) for i in range(n)), arb(0)).upper()) for j in range(n))
        return r, c
    print(f"{name}: n={n} |[A,B]-C|<={err:.1e} min entry>={lo:.1e} (l^inf,l^1) norms A={schur(A)} B={schur(B)}")
    assert err < 1e-60 and lo > -1e-60
    return schur(A), schur(B)
for name, f in (("w=1", lambda i: arb(1)), ("w=1/sqrt(i)", lambda i: 1/arb(i).sqrt()),
                ("w=1/log(i+2)", lambda i: 1/arb(i+2).log())):
    for n in (2, 5, 16, 33, 64):
        nA, nB = check(*solve([f(i) for i in range(1, n)]), [f(i) for i in range(1, n)], name)
        assert max(nA) <= 3.1 and max(nB) <= 152
print("part 2: recursion OK")

# ---------- Part 3: the assembly of Section 3 (finitely many blocks) ----------
def inv_col(M, col): return M.solve(col)
def assemble(f, sizes, tail):
    """order: I_1,x_1,y_1,I_2,x_2,y_2,...; tail = upper bound for sum of later W_j"""
    N = sum(sizes)+2*len(sizes); w = [f(i) for i in range(1, N)]
    A, B = zeros(N), zeros(N); starts = []; p = 0
    for l in sizes: starts.append(p); p += l+2
    W = [w[0]] + [w[st-1] for st in starts[1:]]
    t = [510*(sum(W[k:], arb(0))+tail) for k in range(len(sizes))]
    for k, l in enumerate(sizes):
        st = starts[k]; x = st+l; y = x+1
        AI, BI = solve([w[st+i]/W[k] for i in range(l-1)])
        AI, BI = smul(152*W[k], AI), smul(arb(1)/152, BI)
        for i in range(l):
            for j in range(l): A[st+i, st+j] = AI[i, j]; B[st+i, st+j] = BI[i, j]
        ep = zeros(l, 1); ep[l-1, 0] = w[x-1]
        m = inv_col(smul(2, ident(l)) - BI, ep)
        A[x, x] = t[k]+W[k]; B[x, x] = arb(2); A[y, y] = t[k]
        nx = w[x]/W[k]
        n = inv_col(smul(t[k], ident(l)) - AI, smul(nx, m))
        for i in range(l): A[st+i, x] = m[i, 0]; B[st+i, y] = n[i, 0]
        B[x, y] = nx
        if k:
            g = l+1; AG = arb_mat(g, g, [A[st+j, st+i] for i in range(g) for j in range(g)])  # transpose
            e1 = zeros(g, 1); e1[0, 0] = w[st-1]
            r = inv_col(smul(t[k-1], ident(g)) - AG, e1)
            for j in range(g): B[st-1, st+j] = r[j, 0]
    return A, B, w
A, B, w = assemble(lambda i: 1/arb(i+2).log(), [1, 6, 20, 45], arb(1)/100)
check(A, B, w, "assembled 1/log(i+2)")
A, B, w = assemble(lambda i: 1/arb(i).sqrt(), [3, 8, 30], arb(1)/100)
check(A, B, w, "assembled 1/sqrt(i)")
print("part 3: assembly OK")
