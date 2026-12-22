"""Floating-point sanity check of (5.1) and Proposition S4 (not part of the proof).
Grid n_u x n_v on [0,1]^2, random walk-like curve f of amplitude A in R^4 at the grid scale.
Prints: range of (int k_eps dv')/G_eps, and min E_eps(mu)/I_eps(mu_1) over all SIGNED mu with uniform marginal
(a lower bound for the minimum over probabilities), for several amplitudes."""
import numpy as np
rng=np.random.default_rng(1)
nu,nv,eps=40,40,1/40
u=(np.arange(nu)+.5)/nu; v=(np.arange(nv)+.5)/nv
for A in (0,1,3,10):
    f=np.cumsum(rng.normal(size=(nu,4)),0)*A/np.sqrt(4*nu)
    d2=((f[:,None]-f[None])**2).sum(-1); du=abs(u[:,None]-u[None]); dv=abs(v[:,None]-v[None])
    t=eps+du[:,None,:,None]+dv[None,:,None,:]
    k=np.exp(-d2[:,None,:,None]/(2*t))/(2*np.pi*t)**2
    G=1/(eps+du+d2)
    ratio=k.mean(3)/G[:,None,:]
    k=k.reshape(nu*nv,nu*nv)
    P=np.kron(np.eye(nu),np.ones((1,nv)))           # marginal map
    S=P@np.linalg.solve(k+1e-9*np.eye(nu*nv),P.T)   # min mu'k mu given P mu=m is m'S^-1 m
    m=np.ones(nu)/nu
    w=np.linalg.eigvalsh(k)[0]
    print(f"A={A:2d}  (5.1) ratio in [{ratio.min():.4f},{ratio.max():.4f}]  min E/I={m@np.linalg.solve(S,m)/(m@G@m):.4f}  min eig k={w:.1e}")
