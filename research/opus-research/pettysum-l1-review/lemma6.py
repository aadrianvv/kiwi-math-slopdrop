"""Floating test of section 5 (Theorem 4), k = 3, three odd a_j, d = 1 mod 4 (N = d+1 = 2 mod 4, n = N+2, f = 2), beta = p/2.
Builds B_j of Lemma 6 literally (rank reduction, weights, normalisation), prints rank B_j, max entry, max row norm of E_j and ||F_0||_HS / (log n/sqrt n);
for small N also runs minimum-norm Newton from these points in R^d and prints the largest |distance - 1| and the size of the change."""
import numpy as np, sys
rng = np.random.default_rng(5)
def run(a, beta, newton):
    N = sum(a)+1; n = N+2; f = 2; h = n//2; assert n % 4 == 0 and all(x % 2 for x in a)
    ap = [a[0]+f, a[1], a[2]]; real = [(1,0),(0,h//2),(1,h//2)]
    cx = [(e,x) for e in (0,1) for x in range(1,h//2)]; cx = [cx[i] for i in rng.permutation(len(cx))]; S = []
    for x, r in zip(ap, real):
        s = [r]
        while len(s) < x: c = cx.pop(); s += [c, (c[0], h-c[1])]
        S.append(s)
    assert not cx
    ind = [np.zeros((2,h)) for _ in S]
    for I, s in zip(ind, S):
        for m in s: I[m] = 1
    v = np.ones((2,h)); v[0,0] = 0
    ft = lambda w: np.fft.fft2(w).real
    for it in range(3000):
        F = np.zeros((2,h))
        for I in ind:
            V = (v*I).sum(); y = 1-ft(v*I)/V; y[y < 1e-12] = 0; F += np.fft.ifft2(V-V*y**beta).real
        new = np.maximum(0, v+.9*(1-F)/beta); new[0,0] = 0; e = abs(new-v).max(); v = new
        if e < 1e-13: break
    assert v.ravel()[1:].min() > 0
    el = [(e,x) for e in (0,1) for x in range(h)]; E = np.array(el)
    d0 = (E[:,None,0]-E[None,:,0]) % 2; d1 = (E[:,None,1]-E[None,:,1]) % h
    mat = lambda w: ft(w)[d0, d1]                      # sum_m w_m chi_m(g-h)
    D = rng.choice(n, f, replace=False); P = np.setdiff1d(np.arange(n), D)
    Pj = [mat(I)/n for I in ind]; Z = mat(np.where(v > 0, np.sqrt(v)-1, 0))/n; q = [(v*I).sum()/n for I in ind]; p = [x/n for x in ap]
    Phi = [mat(v*I)[np.ix_(P,P)]/(v*I).sum() for I in ind]; X = Z[np.ix_(P,P)]
    W = [Q[np.ix_(P,D)] for Q in Pj]; A = [Q[np.ix_(P,P)] for Q in Pj]
    G = []
    for j in range(3):
        U = np.linalg.qr(W[j])[0]; G.append(U@(U.T@A[j]@U)@U.T)
    Th = np.diag([1/p[1], 1/p[2]])+1/p[0]; w, U = np.linalg.eigh(Th); H = U@np.diag(np.sqrt(w))@U.T
    A2 = [A[j]-G[j] for j in range(3)]
    for j in (1,2):
        y = H[j-1,0]*W[1]+H[j-1,1]*W[2]; A2[j] = A2[j]+y@y.T
    I_ = np.eye(N); B = []
    for j in range(3):
        b = (I_+X)@A2[j]@(I_+X)/q[j]; s = np.sqrt(np.diag(b)); B.append(b/s/s[:,None])
    rk = [np.linalg.matrix_rank(b, tol=1e-8, hermitian=True) for b in B]
    off = 1-I_; F0 = off*(sum(q[j]*np.clip(1-B[j],0,None)**beta for j in range(3))-1); L = np.log(n)/np.sqrt(n)
    print(a, 'p', 2*beta, 'ranks', rk, 'max|B| %.3f' % max(abs(b*off).max() for b in B), 'row E %.3f' % max(np.sqrt(((b-f_)**2*off).sum(1)).max() for b, f_ in zip(B, Phi)),
          '|F0|_HS %.3f' % np.linalg.norm(F0), 'ratio %.3f' % (np.linalg.norm(F0)/L), flush=True)
    if not newton: return
    x = []
    for j in range(3):
        w, U = np.linalg.eigh(B[j]); x.append(U[:,-a[j]:]*np.sqrt(np.clip(w[-a[j]:],0,None))*np.sqrt(q[j]**(1/beta)/2))
    x = np.hstack(x); x0 = x.copy(); I, J = np.triu_indices(N,1); m = len(I); ar = np.arange(m)
    for it in range(12):
        F = -np.ones(m); Jm = np.zeros((m, N*N-N)); o = 0
        for c in a:
            y = x[I,o:o+c]-x[J,o:o+c]; l = np.sqrt((y*y).sum(1)); F += l**(2*beta)
            for t in range(c):
                g = 2*beta*l**(2*beta-2)*y[:,t]; Jm[ar, I*(N-1)+o+t] = g; Jm[ar, J*(N-1)+o+t] = -g
            o += c
        if abs(F).max() < 1e-13: break
        x = x-(Jm.T@np.linalg.solve(Jm@Jm.T, F)).reshape(N, N-1)
    print('   Newton: N =', N, 'points in R^%d,' % (N-1), 'max|dist^p-1| = %.1e' % abs(F).max(), 'steps', it, '|change|_F/|x|_F = %.3f' % (np.linalg.norm(x-x0)/np.linalg.norm(x0)), flush=True)
for a in ((15,23,23),(19,21,21),(23,23,23),(15,27,27)): run(a, .5, True)
run((9,13,15), .75, True)
for a in ((39,41,41),(79,81,81),(159,161,161),(319,321,321),(639,641,641)): run(a, .5, False)
