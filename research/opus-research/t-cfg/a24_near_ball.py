# local version of CFG A24: maximise (3/2)(E-2B)/max_H D_H, D_H = sum_{k>=2}(k^2-1)2|c_k|^2/(1-t^2)^2
import numpy as np, sys
from scipy.special import sph_harm_y
from scipy.optimize import minimize
L=int(sys.argv[1]); even=int(sys.argv[2]); seeds=int(sys.argv[3])
idx=[(l,m) for l in range(2,L+1) if (not even or l%2==0) for m in range(-l,l+1)]
W=np.array([1.5*(l*(l+1)-2) for l,m in idx])/(4*np.pi)
def Y(P):
    th=np.arccos(np.clip(P[...,2],-1,1)); ph=np.arctan2(P[...,1],P[...,0])
    out=np.empty(P.shape[:-1]+(len(idx),))
    for j,(l,m) in enumerate(idx):
        y=sph_harm_y(l,abs(m),th,ph)
        out[...,j]= y.real if m==0 else (np.sqrt(2)*y.real if m>0 else np.sqrt(2)*y.imag)
    return out
def planes(nN,ts):
    i=np.arange(nN)+.5; z=1-2*i/nN; ph=i*np.pi*(1+5**.5)
    N=np.stack([np.sqrt(1-z*z)*np.cos(ph),np.sqrt(1-z*z)*np.sin(ph),z],-1)
    M=[]
    K=2*L+2; al=2*np.pi*np.arange(K)/K
    for n in N:
        a=np.cross(n,[1,0,0] if abs(n[0])<.7 else [0,1,0]); a/=np.linalg.norm(a); b=np.cross(n,a)
        for t in ts:
            s=np.sqrt(1-t*t)
            P=t*n+s*(np.outer(np.cos(al),a)+np.outer(np.sin(al),b))
            F=np.fft.fft(Y(P),axis=0)/K
            k=np.arange(2,L+1); G=F[2:L+1]*np.sqrt(2*(k*k-1))[:,None]/s**2
            M.append(np.concatenate([G.real,G.imag]))
    return np.array(M)
ts=[0,.35,.65,.9,.99]
M=planes(400,ts)
M2=planes(1500,[0,.1,.2,.3,.4,.5,.6,.7,.8,.9,.95,.99,.999])
def D(M,a): return ((M@a)**2).sum(1)
best=(0,None)
for s in range(seeds):
    r=np.random.default_rng(s); a=r.normal(size=len(idx))/np.array([l**4 for l,m in idx])
    for p in [4,10,30,100,300]:
        def f(a):
            v=M@a; d=(v**2).sum(1); mx=d.max(); w=(d/mx)**(p-1); S=(w*d/mx).mean()
            lg=np.log(mx)+np.log(S)/p; g=np.einsum('hij,hi,h->j',M,v,w)*2/mx/S/len(d)
            q=(W*a*a).sum(); return lg-np.log(q), g-2*W*a/q
        o=minimize(f,a,jac=True,method='L-BFGS-B',options=dict(maxiter=1500)); a=o.x/np.linalg.norm(o.x)
    R=(W*a*a).sum()/D(M,a).max(); d=D(M2,a); R2=(W*a*a).sum()/d.max()
    print(s,R,R2,flush=True)
    if R2>best[0]: best=(R2,a)
np.save(f'a24_{L}_{even}.npy',best[1]); a=best[1]
for (l,m),x in zip(idx,a): 
    if abs(x)>.02*abs(a).max(): print(l,m,round(x,4))
