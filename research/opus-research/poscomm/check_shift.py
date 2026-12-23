# Theorem 2 (weighted shifts, arbitrary null weights): finite solution for the unweighted shift,
# its transfer to arbitrary weights (zeros allowed), and the seam assembly.  Ball arithmetic.
import random
from flint import arb, arb_mat, ctx
ctx.prec = 300
PHI, SS, K = 576, 96, 400
h = [arb(0)]*(K+1)                      # h(t) = sum h_k t^k,  h(s-h)=t
h[1] = arb(1)/SS
for k in range(2, K+1):
    h[k] = h[k-1]*arb(2*(2*k-3))/arb(k)/arb(SS)**2*1   # Catalan recursion C_{k-1} = 2(2k-3)/k C_{k-2}
def I(n): return arb_mat(n, n, [arb(int(i==j)) for i in range(n) for j in range(n)])
def shift(v):
    n = len(v)+1
    return arb_mat(n, n, [v[i] if j == i+1 else arb(0) for i in range(n) for j in range(n)])
def hser(P, phi=1):
    n = P.nrows(); X = arb_mat(n, n)
    for k in range(K, 0, -1): X = P*arb(phi)*(X + I(n)*h[k])
    return X
def solve(n):
    if n == 1: return arb_mat(1,1), arb_mat(1,1)
    if n % 2:
        A, B = solve(n+1)
        cut = lambda M: arb_mat(n, n, [M[i,j] for i in range(n) for j in range(n)])
        return cut(A), cut(B)
    k = n//2; A1, B1 = solve(k)
    P, Q = A1*arb(152), B1*(arb(1)/152)
    H = hser(P); T = Q + P*(arb(1)/PHI); Z = H*T - T*H
    def join(X, Y, W, V):
        M = arb_mat(n, n)
        for i in range(k):
            for j in range(k):
                M[2*i,2*j], M[2*i,2*j+1], M[2*i+1,2*j], M[2*i+1,2*j+1] = X[i,j], Y[i,j], W[i,j], V[i,j]
        return M
    A = join(I(k)+T, arb_mat(k,k), Z, T)
    B = join(I(k)*arb(SS)-H, I(k), arb_mat(k,k), H) + hser(A, PHI)
    return A, B
up = lambda x: float(abs(x).upper())
def wiener(M):
    n = M.nrows(); return sum(max(up(M[i,i+d]) for i in range(n-d)) for d in range(n))
def err(M): return max(up(M[i,j]) for i in range(M.nrows()) for j in range(M.ncols()))
def neg(M): return any(M[i,j] < 0 for i in range(M.nrows()) for j in range(M.ncols()))
def low(M): return max([up(M[i,j]) for i in range(M.nrows()) for j in range(i)] or [0.])
def n1(M): return max(sum(up(M[i,j]) for i in range(M.nrows())) for j in range(M.ncols()))
def ninf(M): return max(sum(up(M[i,j]) for j in range(M.ncols())) for i in range(M.nrows()))
def transfer(M, v):
    n = M.nrows(); X = arb_mat(n, n)
    for i in range(n):
        p = arb(1)
        for j in range(i, n):
            X[i,j] = M[i,j]*p
            if j < n-1: p = p*v[j]
    return X
cache = {}
def sol(n):
    if n not in cache: cache[n] = solve(n)
    return cache[n]
print("Proposition 1: n, W-norm A, W-norm B, error, negative entry, max below diagonal")
for n in (2, 3, 7, 16, 33, 64):
    A, B = sol(n); E = A*B - B*A - shift([arb(1)]*(n-1))
    print(n, round(wiener(A),4), round(wiener(B),3), "%.1e"%err(E), neg(A) or neg(B), low(A), low(B))
    assert wiener(A) <= 3.1 and wiener(B) <= 152 and err(E) < 1e-60 and not neg(A) and not neg(B)
rng = random.Random(1)
print("Transfer to arbitrary weights in [0,1], zeros included")
for t in range(4):
    n = 33; v = [arb(rng.choice([0, 1, rng.randrange(1000), rng.randrange(1000)]))/1000 for _ in range(n-1)]
    A, B = (transfer(M, v) for M in sol(n)); E = A*B - B*A - shift(v)
    assert err(E) < 1e-60 and not neg(A) and not neg(B) and max(n1(A),ninf(A)) <= 3.1 and max(n1(B),ninf(B)) <= 152
    print("ok, norms", round(max(n1(A),ninf(A)),3), round(max(n1(B),ninf(B)),3))
print("Assembly with non-monotone weights")
lens = [5, 8, 1, 9, 4]; tot = sum(lens)+2*len(lens)
w = [arb(rng.choice([0,1,2,5,9]))/10/arb(100)**0 for _ in range(tot)]
pos = 0; starts = []
for L in lens: starts.append(pos); pos += L+2
for k, st in enumerate(starts):
    for i in range(st, st+lens[k]+2): w[i] = w[i]/arb(100)**k
wf = [float(x.mid()) for x in w]
Wk = [arb(1)/2 + arb(max(wf))] + [arb(2)**(-(k+1)) + max(w[starts[k]-1:], key=lambda x: float(x.mid())) for k in range(1, len(lens))]
tk = [510*sum(Wk[k:], arb(0)) for k in range(len(lens))]
A, B = arb_mat(tot, tot), arb_mat(tot, tot); AG = []
def put(M, X, r, c):
    for i in range(X.nrows()):
        for j in range(X.ncols()): M[r+i, c+j] = X[i,j]
for k, st in enumerate(starts):
    L = lens[k]; v = [w[i]/Wk[k] for i in range(st, st+L-1)]
    a, b = (transfer(M, v) for M in sol(L)); a = a*(152*Wk[k]); b = b*(arb(1)/152)
    e = arb_mat(L, 1); e[L-1,0] = w[st+L-1]
    m = (I(L)*arb(2)-b).solve(e)
    G = arb_mat(L+1, L+1); put(G, a, 0, 0); put(G, m, 0, L); G[L,L] = tk[k]+Wk[k]
    H = arb_mat(L+1, L+1); put(H, b, 0, 0); H[L,L] = arb(2)
    put(A, G, st, st); put(B, H, st, st); A[st+L+1, st+L+1] = tk[k]; AG.append(max(n1(G), ninf(G)))
    nx = w[st+L]/Wk[k]; nn = (I(L)*tk[k]-a).solve(m)*nx
    put(B, nn, st, st+L+1); B[st+L, st+L+1] = nx
    if k:
        f = arb_mat(L+1, 1); f[0,0] = w[st-1]
        r = (I(L+1)*tk[k-1]-G).transpose().solve(f).transpose(); put(B, r, st-1, st)
E = A*B - B*A - shift(w[:tot-1])
print("error %.1e"%err(E), "negative:", neg(A) or neg(B), "norm B <=", round(max(n1(B),ninf(B)),3), "block norms of A", ["%.1f"%x for x in AG])
assert err(E) < 1e-60 and not neg(A) and not neg(B) and max(n1(B),ninf(B)) <= 4.1
print("check_shift: OK")
