"""5.2(iii) of pettysum-l1/PROOF.md for f = 0, G = Z_n (n odd), v = 1. L commutes with translations; writing
T(g,h) = chi_u(h) chi_{u/2}(g-h) tau(g-h), tau even, the u-block is  I - sum_{j=0..k} q_j a_j a_j^T,
a_j(x) = phi_j(x) cos(pi-type character u/2 at x), x != 0, phi_0 = n^{-1/2}, q_0 = 1.  For u != 0 the block is orthogonal to C;
for u = 0 the block restricted to C^perp is the identity.  So min eigenvalue = 1 - max_u lambda_max(Gram)."""
import numpy as np
rng = np.random.default_rng(3)
def run(n, a):
    pr = rng.permutation(np.arange(1, (n+1)//2)); o = 0; ph = [np.full(n, n**-.5)]; q = [1.]
    for x in a:
        w = np.zeros(n); s = pr[o:o+x//2]; o += x//2; w[s] = w[n-s] = 1/x; ph.append(np.fft.fft(w).real); q.append(x/n)
    assert o == len(pr)
    # <a_i,a_j>(u) = 1/2 sum_{x!=0} phi_i phi_j (1+chi_u(x))
    K = len(q); G = np.zeros((n, K, K))
    for i in range(K):
        for j in range(K):
            y = ph[i]*ph[j]; y[0] = 0; G[:, i, j] = .5*(y.sum()+np.fft.fft(y).real)*np.sqrt(q[i]*q[j])
    return 1-np.linalg.eigvalsh(G[1:])[:, -1].max()
for n, a in ((21,(6,6,8)),(61,(20,20,20)),(201,(66,66,68)),(401,(130,134,136)),(801,(266,266,268)),(3001,(1000,)*3),(10001,(3000,3000,4000)),(100001,(30000,30000,40000)),(1000001,(300000,300000,400000)),(100001,(2000,48000,50000))):
    m = run(n, a); print(n, a, 'min eig %.4f' % m, '(1/2-min)/sqrt(log n/n) = %.3f' % ((.5-m)/np.sqrt(np.log(n)/n)), flush=True)
