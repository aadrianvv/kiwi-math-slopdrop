"""Floating-point sanity check (not part of the proof).
Radial data in the planar annulus 1<r<2.  u = f + (r z)'/r, |z|<=1, z(1)=z(2)=0; q = r z solves the double
obstacle problem  min 1/2 int (r f + q')^2 / r dr, |q| <= r  (primal-dual active set method).
Prints, for data with more and more oscillations at fixed C^2 size, the number of flat bands, the largest
ratio  |u'(edge)| / band width  over thin interior bands, and the total variation of u'."""
import numpy as np
from scipy.linalg import solve_banded

def solve(f, n):
    r = np.linspace(1, 2, n + 1); h = r[1] - r[0]
    rm = (r[1:] + r[:-1]) / 2
    # unknown q_1..q_{n-1}; stationarity: -( (f + q'/r) )' = -mu
    c = 1 / (rm * h * h)
    main = c[:-1] + c[1:]
    b = (f(rm[1:]) - f(rm[:-1])) / h
    obs = r[1:-1]
    state = np.zeros(n - 1, int); q = np.zeros(n - 1)
    for it in range(20000):
        ab = np.zeros((3, n - 1)); ab[1] = main; ab[0, 1:] = -c[1:-1]; ab[2, :-1] = -c[1:-1]
        rhs = b.copy(); act = state != 0
        idx = np.where(act)[0]
        ab[1, idx] = 1; rhs[idx] = state[idx] * obs[idx]
        up = idx[idx + 1 < n - 1]; ab[0, up + 1] = 0
        lo = idx[idx - 1 >= 0]; ab[2, lo - 1] = 0
        q = solve_banded((1, 1), ab, rhs)
        qq = np.concatenate([[0], q, [0]])
        u = f(rm) + np.diff(qq) / (h * rm)
        mu = np.diff(u) / h            # = u' at nodes, multiplier
        new = np.where(state == 0, np.where(q > obs * (1 + 1e-13), 1, np.where(q < -obs * (1 + 1e-13), -1, 0)),
                       np.where(state * mu > 0, state, 0))
        if (new == state).all():
            return r[1:-1], u, mu, state, it
        state = new
    raise RuntimeError("active set did not converge")

if __name__ == "__main__":
    print(" k  bands  max ratio  TV(u')")
    for k in (5, 10, 20, 40, 80):
        # C^2 size independent of k; the oscillation makes f' change sign about k times
        g = lambda r, k=k: 400.0 / k * (r - 1.5) + 100 * np.cos(2 * np.pi * k * (r + 0.1 * r ** 2)) / k ** 2
        r, u, du, st, it = solve(g, 4000)
        flat = st == 0
        e = np.flatnonzero(np.diff(flat.astype(int)))
        ratios = []; bands = 0
        for a, b in zip(e[:-1], e[1:]):
            if flat[a + 1]:                       # band = (a, b]
                bands += 1; w = r[b] - r[a]
                ratios += [abs(du[a]) / w, abs(du[min(b + 1, len(du) - 1)]) / w]
        print(f"{k:3d} {bands:5d} {max(ratios) if ratios else float('nan'):10.1f} {np.abs(np.diff(du)).sum():9.1f}")
