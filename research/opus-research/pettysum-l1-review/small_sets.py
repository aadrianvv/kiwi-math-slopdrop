"""Floating test of Proposition 5 / Theorem 3 with very small sets next to big ones, p = 1 (k(1-beta) > 1): fixed point of Lemma 2, all v_m > 0 ?"""
import numpy as np
from points import sets, fsum
for n, a in ((1001,(2,4,994)),(1001,(2,2,2,994)),(1002,(1,2,998)),(2001,(2,2,2,2,2,1990)),(2001,(6,10,984,1000)),(3001,(2,8,1490,1500)),(60,(1,2,56)),(31,(2,2,2,24)),(31,(2,)*15)):
    S = sets(n, a); v = np.zeros(n); v[1:] = 1
    for it in range(4000):
        new = np.maximum(0, v+1.0*(1-fsum(n, S, v, .5))); new[0] = 0; d = abs(new-v).max(); v = new
        if d < 1e-11: break
    f = fsum(n, S, v, .5)
    print(n, a if len(a) < 9 else '15 x 2', 'min v %.4f max v %.4f' % (v[1:].min(), v[1:].max()), 'residual %.1e' % abs(f[1:]-1).max(), 'it', it, flush=True)
