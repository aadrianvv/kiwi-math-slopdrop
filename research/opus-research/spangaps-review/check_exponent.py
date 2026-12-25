# Floating-point check of (3.0), of the bounded ratios in (3.1), (3.4), (3.5) and of the exponent 3/4 (exploration only).
# y stays above running max of x minus v0; h(u,v)=Im(u+iv)^{3/2}.
import numpy as np
rng=np.random.default_rng(7)
M=100000; v0=20.; n=25600      # unit time steps; v0>>1 keeps the discretisation error small
x=np.zeros(M);y=np.zeros(M);xb=np.zeros(M)
h=lambda u,v: np.imag((u+1j*v)**1.5)
h0=h(0.,v0); out=[400*2**k for k in range(7)]; prev=None
for t in range(1,n+1):
    k=len(x)
    # exact running maximum of x over a unit step (Brownian bridge maximum)
    dx=rng.standard_normal(k); E=rng.exponential(size=k)
    mx=x+(dx+np.sqrt(dx*dx+2*E))/2
    x=x+dx; xb=np.maximum(xb,mx); y=y+rng.standard_normal(k)
    a=v0+y-xb>=0; x,y,xb=x[a],y[a],xb[a]
    if t in out:
        p=len(x)/M; mart=h(xb-x,v0+y-xb).sum()/M/h0
        r=np.hypot(xb-x,v0+y-xb); q34=np.sqrt(r).sum()/M*t**.5/h0; q35=(h(xb-x,v0+y-xb)*xb).sum()/M/h0/t**.5
        s="" if prev is None else f" local exponent {np.log2(prev/p):.3f}"
        print(f"s={t} P(survive)={p:.5f} P*s^.75/h0={p*t**.75/h0:.3f} E[h;S]/h0={mart:.3f} (3.4)ratio={q34:.3f} (3.5)ratio={q35:.3f}"+s,flush=True); prev=p
