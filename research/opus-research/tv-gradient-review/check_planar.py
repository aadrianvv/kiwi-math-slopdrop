"""Floating-point illustration (not a proof) of the foliation picture, planar strip Omega=(0,3)x(0,1).
Part 1: continue the curves x=psi(y) solving the Euler-Lagrange equation with prescribed volume sigma
        (Newton on the bordered system), get T*(sigma), the convex envelope of j=int T*, hence the predicted u.
Part 2: solve the discrete ROF problem directly (accelerated primal-dual) and compare with the prediction.
Part 3: double-peak data: levels change topology; look at |grad u| around the saddle of u."""
import numpy as np
A, b = 3.0, 0.2
f  = lambda x, y: 12*x + A*np.sin(2*np.pi*x)*(1+b*np.cos(np.pi*y))
fx = lambda x, y: 12 + 2*np.pi*A*np.cos(2*np.pi*x)*(1+b*np.cos(np.pi*y))

def curves(sig, n=60):
    h = 1/n; y = (np.arange(n)+.5)*h
    psi = np.full(n, sig[0]); T = f(psi, y).mean(); P = []; Ts = []; smin = 1e9; lam = []; etas = []
    for s in sig:
        for it in range(40):
            d = np.diff(psi)/h; q = np.sqrt(1+d*d); fl = np.concatenate([[0], d/q, [0]])
            r = np.concatenate([-np.diff(fl)/h + f(psi, y) - T, [psi.mean()-s]])
            c = np.concatenate([[0], 1/q**3, [0]])/h**2
            K = np.zeros((n+1, n+1)); i = np.arange(n)
            K[i, i] = c[:-1]+c[1:]+fx(psi, y); K[i[:-1], i[1:]] = -c[1:-1]; K[i[1:], i[:-1]] = -c[1:-1]
            K[:n, n] = -1; K[n, :n] = h
            dz = np.linalg.solve(K, -r); psi = psi+dz[:n]; T += dz[n]
            if abs(dz).max() < 1e-11: break
        else: raise RuntimeError("Newton failed")
        e = np.zeros(n+1); e[n] = 1; eta = np.linalg.solve(K, e); etas.append(eta[:n].min())
        P.append(psi); Ts.append(T); lam.append(np.linalg.eigvalsh(K[:n, :n])[0])
        smin = min(smin, np.linalg.svd(K, compute_uv=False)[-1])
    return y, np.array(P), np.array(Ts), np.array(lam), np.array(etas), smin

def rof(F, h, iters):
    u = F.copy(); ub = u.copy(); px = np.zeros_like(F); py = np.zeros_like(F)
    L = np.sqrt(8)/h; tau = sg = 1/L
    for k in range(iters):
        gx = np.zeros_like(F); gy = np.zeros_like(F)
        gx[:-1] = (ub[1:]-ub[:-1])/h; gy[:, :-1] = (ub[:, 1:]-ub[:, :-1])/h
        px += sg*gx; py += sg*gy; m = np.maximum(1, np.hypot(px, py)); px /= m; py /= m
        dv = px.copy(); dv[1:] -= px[:-1]; dv += py; dv[:, 1:] -= py[:, :-1]; dv /= h
        un = (u + tau*(dv+F))/(1+tau); th = 1/np.sqrt(1+2*tau); tau *= th; sg /= th
        ub = un + th*(un-u); u = un
    return u

if __name__ == "__main__":
    sig = np.linspace(0.01, 2.99, 1491); y, P, T, lam, etas, smin = curves(sig)
    # energy of {x>psi} minus energy of Omega: length + int f; labels 0 and 3 are the empty curve (length 0)
    j = np.array([np.hypot(1/60, np.diff(p)).sum() + 1/60 for p in P])
    F = lambda x, y: 6*x**2 + A*(1-np.cos(2*np.pi*x))/(2*np.pi)*(1+b*np.cos(np.pi*y))
    j += np.array([F(p, y).mean() for p in P])
    sig = np.concatenate([[0], sig, [3]]); j = np.concatenate([[0], j, [F(3.0, y).mean()]])
    P = np.vstack([0*y, P, 0*y+3]); T = np.concatenate([[T[0]], T, [T[-1]]]); lam = np.concatenate([[9], lam, [9]]); etas = np.concatenate([[9], etas, [9]])
    hull = []
    for i in range(len(sig)):
        while len(hull) > 1 and (j[hull[-1]]-j[hull[-2]])*(sig[i]-sig[hull[-1]]) >= (j[i]-j[hull[-1]])*(sig[hull[-1]]-sig[hull[-2]]): hull.pop()
        hull.append(i)
    dT = np.gradient(T, sig)
    print("lowest Jacobi eigenvalue over all curves %.2f; smallest singular value of bordered matrix %.3f" % (lam.min(), smin))
    print("lowest Jacobi eigenvalue on contact set (stable leaves) %.2f, min eta there %.3f" % (lam[hull[1:-1]].min(), etas[hull[1:-1]].min()))
    Tc = np.interp(sig, sig[hull], T[hull])
    for a, c in zip(hull[:-1], hull[1:]):
        if c-a > 3:
            Tc[a:c+1] = (j[c]-j[a])/(sig[c]-sig[a])
            print("  flat band sigma in (%.3f, %.3f), T* at ends %.3f %.3f, T*'/width at ends %.1f %.1f" % (sig[a], sig[c], T[a], T[c], dT[a]/(sig[c]-sig[a]), dT[c]/(sig[c]-sig[a])))
    for n, its in ((30, 6000), (30, 24000), (60, 24000)):
        h = 1/n; X, Y = np.meshgrid((np.arange(3*n)+.5)*h, (np.arange(n)+.5)*h, indexing="ij")
        u = rof(f(X, Y), h, its)
        pred = np.array([np.interp(X[:, i], np.array([np.interp(Y[0, i], y, p) for p in P]), Tc) for i in range(n)]).T
        w = (X > .75) & (X < 2.25)
        print("grid %d, %d iterations: max |u_ROF-u_pred| on .75<x<2.25: %.3f (range of u there %.2f), mean error %.3f" % (n, its, abs(u-pred)[w].max(), np.ptp(u[w]), abs(u-pred)[w].mean()))
    n = 50; h = 1/n; X, Y = np.meshgrid((np.arange(3*n)+.5)*h, (np.arange(n)+.5)*h, indexing="ij")
    g = 60*np.exp(-8*((X-.8)**2+(Y-.5)**2)) + 60*np.exp(-8*((X-2.2)**2+(Y-.5)**2)); u = rof(g, h, 8000)
    G = np.hypot(np.gradient(u, h, axis=0), np.gradient(u, h, axis=1)); c = (abs(X-1.5) < .06) & (abs(Y-.5) < .06)
    print("double peak: max|grad u| = %.1f, near the saddle (1.5,.5): %.4f (data: %.2f); u there %.3f" % (G.max(), G[c].max(), np.hypot(np.gradient(g, h, axis=0), np.gradient(g, h, axis=1))[c].max(), u[c].mean()))
