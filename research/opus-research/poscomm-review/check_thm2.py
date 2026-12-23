# Independent test of Theorem 2 of poscomm/PROOF.md, written from the text (not from check_shift.py).
# h(P) = 48 - (2304-P)^(1/2) is computed by the triangular square-root recurrence, not by the power series.
# Arithmetic: mpmath, 120 digits.  Needs numpy, mpmath.  About 1 minute.  Last line: check_thm2: OK
import numpy as np, random
from mpmath import mp, mpf, sqrt
mp.dps = 120; TOL = mpf(10)**-90
Z = lambda a, b: np.array([[mpf(0)]*b for _ in range(a)], dtype=object).reshape(a, b)
def I(n):
    M = Z(n, n)
    for i in range(n): M[i, i] = mpf(1)
    return M
def sqrt_tri(M):
    n = len(M); S = Z(n, n)
    for j in range(n):
        S[j, j] = sqrt(M[j, j])
        for i in range(j-1, -1, -1):
            S[i, j] = (M[i, j]-sum((S[i, k]*S[k, j] for k in range(i+1, j)), mpf(0)))/(S[i, i]+S[j, j])
    return S
hh = lambda P: 48*I(len(P))-sqrt_tri(2304*I(len(P))-P)
def solve(n):
    if n == 1: return Z(1, 1), Z(1, 1)
    if n % 2: A, B = solve(n+1); return A[:n, :n], B[:n, :n]
    k = n//2; a, b = solve(k); P, Q = 152*a, b/152; h = hh(P); T = Q+P/576; A, B0 = Z(n, n), Z(n, n)
    A[::2, ::2] = I(k)+T; A[1::2, ::2] = h.dot(T)-T.dot(h); A[1::2, 1::2] = T
    B0[::2, ::2] = 96*I(k)-h; B0[::2, 1::2] = I(k); B0[1::2, 1::2] = h
    return A, B0+hh(576*A)
def inv_tri(M):                       # inverse of an upper triangular matrix
    n = len(M); X = Z(n, n)
    for j in range(n):
        X[j, j] = 1/M[j, j]
        for i in range(j-1, -1, -1): X[i, j] = -sum(M[i, k]*X[k, j] for k in range(i+1, j+1))/M[i, i]
    return X
sh = lambda w, n: np.array([[w[i] if j == i+1 else mpf(0) for j in range(n)] for i in range(n)], dtype=object)
n1 = lambda M: max(sum(abs(x) for x in M[:, j]) for j in range(M.shape[1]))
ni = lambda M: n1(M.T); nn = lambda M: max(n1(M), ni(M))
cache = {}
def twist(M, v):
    M = M.copy(); n = len(M)
    for i in range(n):
        p = mpf(1)
        for j in range(i, n):
            M[i, j] = M[i, j]*p
            if j < n-1: p = p*v[j]
    return M
def assemble(wfun, K, name):
    # greedy choice of the pieces exactly as in the text: y_{k-1} so far out that W_k <= 2^(1-k)
    H = 4000; w = [mpf(wfun(i)) for i in range(H)]; suf = [mpf(0)]*(H+1)
    for i in range(H-1, -1, -1): suf[i] = max(w[i], suf[i+1])
    st, ln, W, pos = [], [], [mpf(1)/2+suf[0]], 0
    for k in range(1, K+1):
        L = 1+(k % 3)
        while suf[pos+L+1] > mpf(2)**-(k+1): L += 1
        st.append(pos); ln.append(L); W.append(mpf(2)**-(k+1)+suf[pos+L+1]); pos += L+2
    N = pos; t = [510*sum(W[k:]) for k in range(K+1)]           # finite section: tail of the series dropped
    A, B = Z(N, N), Z(N, N); nA = []
    for k in range(K):
        L, s, Wk = ln[k], st[k], W[k]; f, l, x, y = s, s+L-1, s+L, s+L+1
        assert all(w[i] <= Wk for i in range(max(s-1, 0), y+1)) and t[k] >= t[k+1]+510*W[k+1]
        if L not in cache: cache[L] = solve(L)
        v = [w[i]/Wk for i in range(s, l)]; Ak = 152*Wk*twist(cache[L][0], v); Bk = twist(cache[L][1], v)/152
        m = w[l]*inv_tri(2*I(L)-Bk)[:, L-1]; G = Z(L+1, L+1); G[:L, :L] = Ak; G[:L, L] = m; G[L, L] = t[k]+Wk
        A[s:x+1, s:x+1] = G; A[y, y] = t[k]; B[s:x, s:x] = Bk; B[x, x] = mpf(2)
        c = w[x]/Wk; B[x, y] = c; B[s:x, y] = c*inv_tri(t[k]*I(L)-Ak).dot(m)
        if k: B[s-1, s:x+1] = w[s-1]*inv_tri(t[k-1]*I(L+1)-G)[0, :]
        nA.append(nn(G)); assert nn(G) <= 474*Wk+t[k]
    E = A.dot(B)-B.dot(A)-sh(w, N)
    assert max(abs(e) for e in E.ravel()) < TOL and min(min(A.ravel()), min(B.ravel())) >= 0
    assert all(A[i, j] == 0 and B[i, j] == 0 for i in range(N) for j in range(i)) and nn(B) <= mpf('4.1')
    print(name, "pieces", ln, "error %.0e" % max(abs(e) for e in E.ravel()), "||B||<=%.3f" % nn(B), "block norms of A", ["%.3g" % x for x in nA])
for n in range(1, 25):
    A, B = solve(n); E = A.dot(B)-B.dot(A)-sh([mpf(1)]*n, n)
    wn = lambda M: sum(max(abs(M[i, i+d]) for i in range(n-d)) for d in range(n))
    assert max(abs(e) for e in E.ravel()) < TOL and min(min(A.ravel()), min(B.ravel())) >= 0 and wn(A) <= mpf('3.1') and wn(B) <= 152
print("Proposition 5, n <= 24: ok; |A|_W = %.4f |B|_W = %.3f at n = 24" % (wn(A), wn(B)))
R = random.Random(7); r = [R.random() for _ in range(4000)]
assemble(lambda i: 0 if i % 3 == 1 else r[i]/(1+i/4), 5, "zeros, random order:")
assemble(lambda i: 1/(1+i//2) if i % 2 else 1/(2+i)**2, 5, "alternating large and small:")
assemble(lambda i: 0 if i < 6 else 5/(i-4), 4, "zeros first, then a jump:")
assemble(lambda i: 0, 4, "zero operator:")
print("check_thm2: OK")
