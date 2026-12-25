"""(a) plateau test for E N^2/(E N)^2 in r with common random numbers (a logarithm in r would show as growth);
(b) control: (5) with delta*(a_j^2+a_{p+1}^2) instead of delta*(a_j+a_{p+1})^2 must fail (ratio -> 0)."""
import numpy as np, check5 as c
for (p, l, n) in ((1, 1, 15000), (1, 2, 15000)):
    for r in (1e-2, 1e-3, 1e-4, 1e-6, 1e-8):
        c.rng = np.random.default_rng(5); m, e = c.moments(p, l, r, n); print('ZY'[l-1], p, r, f'{m:.1f} +- {e:.1f}', flush=True)
par = np.array([[1.]]); 
for x in (1e-1, 1e-2, 1e-3, 1e-4):
    K1 = np.array([[1.5], [4.5]]); K2 = K1+x; r = 1e-3; C = c.cov(par, 0, 1., r, 1.2, K1, 1.7, K2)
    S = C[2:, 2:]-C[2:, :2]@np.linalg.solve(C[:2, :2], C[:2, 2:])
    a = np.array([1., -1.]); print('control delta=.5, delta_i=%g: V(1,-1)=%.2e  wrong form=%.2e  form (5)=%.2e' % (x, a@S@a, 1+2*x, 2*x))
