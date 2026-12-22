"""Floating-point checks for the review (independent code; not a proof).
 1. Claim (5.1): int_0^b phi_{tau+s}(y) ds compared with 1/(tau+|y|^2), by the exact antiderivative.
 2. The curve of Section 5.3, one amplitude A frozen at every level: per-scale energy cost, modulus ratio."""
import numpy as np
rng=np.random.default_rng(7)
# phi_t(y)=(2 pi t)^-2 exp(-q/2t), q=|y|^2 ; antiderivative in t: exp(-q/2t)/(2 pi^2 q)  (q>0), -1/(4 pi^2 t) (q=0)
def I(tau,q,b):
    F=lambda t: np.exp(-q/(2*t))/(2*np.pi**2*q)
    return F(tau+b)-F(tau) if q>0 else (1/tau-1/(tau+b))/(4*np.pi**2)
b=0.5
for qmax in (1,4,16):
    r=[I(t,q,b)*(t+q) for t in np.logspace(-9,np.log10(2),60) for q in [0]+list(np.logspace(-9,np.log10(qmax),60))]
    print(f"(5.1) beta=1/2 |y|^2<={qmax:2d}: ratio in [{min(r):.2e},{max(r):.3f}]")
def ball(n):
    x=rng.normal(size=(n,4)); return x/np.linalg.norm(x,axis=1)[:,None]*rng.random((n,1))**.25
class Curve:                       # f = sum_n 2^-n lam_n sum_j xi T(4^n t - j/2)
    def __init__(s,lam): s.lam=lam; s.xi=[None]+[ball(2*4**n) for n in range(1,len(lam))]
    def __call__(s,t):
        out=np.zeros((len(t),4))
        for n in range(1,len(s.lam)):
            y=4.**n*t; j=np.floor(2*y).astype(int)
            for jj in (j,j-1):
                ok=(jj>=0)&(jj<=2*4**n-2); T=np.maximum(0,1-abs(2*(y-jj/2)-1))
                out+=2.**-n*s.lam[n]*(ok*T)[:,None]*s.xi[n][np.clip(jj,0,2*4**n-1)]
        return out
N=9; M=400000
print("amplitude A | mean of h/(h+|df|^2) at |ds|~h=4^-5, times A^2 | sup |df|/(sqrt h A)")
for A in (1,2,4,8,16,32):
    lam=[A]*(N+1)                  # frozen amplitude: scale-by-scale cost
    f=Curve(lam); h=4.**-5
    s=.25+.5*rng.random(M); d=h*(.25+.75*rng.random(M)); D=((f(s)-f(s+d))**2).sum(1)
    print(f"{A:4d} | {(h/(d+D)).mean()*A*A:7.2f} +- {(h/(d+D)).std()/M**.5*A*A:.2f} | {np.sqrt(D/h).max()/A:.2f}")
