"""Exploratory floating point: maximise affine area over SO(k)xSO(n-k)-invariant bodies inside random
polygonal SO(k)xSO(n-k)-invariant containers, from many random starts. Unknown: profile curvature radius R(phi)."""
import os; os.environ["OMP_NUM_THREADS"]="1"
import numpy as np,sys
from scipy.optimize import minimize
def problem(n,k,normals,off,M=36):
    ph=(np.arange(M)+.5)*np.pi/2/M; dp=np.pi/2/M; d=n-k-1; q=n/(n+1)
    c,s=np.cos(ph),np.sin(ph)
    Yy=np.triu(np.tile(s*dp,(M,1)),1)+np.diag(s*dp/2); Rr=np.tril(np.tile(c*dp,(M,1)),-1)+np.diag(c*dp/2)
    W=c**(k-1)*s**d*dp
    lw=np.log(W)
    def lf(x):   # log Omega and gradient, x=log R
        R=np.exp(x);y=Yy@R;r=Rr@R
        e=q*(x+(k-1)*np.log(y/c)+d*np.log(r/s))+lw; m=e.max(); E=np.exp(e-m);S=E.sum();E/=S
        g=q*(E+R*(Yy.T@((k-1)*E/y)+Rr.T@(d*E/r)))
        return m+np.log(S),g
    # support value at angle a: sum over phi<a contributes to r.. h(a)=∫_{phi>a}R sin(phi) cos a+∫_{phi<a}R cos(phi) sin a
    A=np.array([[ (np.sin(p)*np.cos(a) if p>a else np.cos(p)*np.sin(a))*dp for p in ph] for a in normals])/np.array(off)[:,None]
    return lf,A
def solve(lf,A,x0):
    # penalty-free: SLSQP with constraints log(A e^x)<=0
    con={'type':'ineq','fun':lambda x:-np.log(A@np.exp(x)),'jac':lambda x:-(A*np.exp(x))/(A@np.exp(x))[:,None]}
    x0=x0-np.log((A@np.exp(x0)).max())
    f=lambda x:(-lf(x)[0],-lf(x)[1])
    r=minimize(f,x0,jac=True,method='SLSQP',constraints=[con],bounds=[(-25,12)]*len(x0),options=dict(maxiter=400,ftol=1e-13))
    return -r.fun if (A@np.exp(r.x)).max()<1+1e-6 else np.nan,r.x
if __name__=="__main__":
    rng=np.random.default_rng(3)
    for n,k in((4,2),(5,2),(8,4),(12,4)):
        for t in range(4):
            j=0 if t==0 else rng.integers(1,4)
            a=np.concatenate([[0,np.pi/2],np.sort(rng.uniform(.1,1.47,j))]); off=[1,1]+[max(np.cos(v),np.sin(v))+ rng.uniform(.02,.95)*(np.cos(v)+np.sin(v)-max(np.cos(v),np.sin(v))) for v in a[2:]]
            lf,A=problem(n,k,a,off); M=A.shape[1]; phi=np.linspace(0,1,M); vals=[];hs=[]
            for s in range(8):
                x0=sum(rng.normal(0,2.0)*np.cos(np.pi*i*phi) for i in range(1,5))
                v,x=solve(lf,A,x0); vals.append(v); hs.append(x)
            vals=np.array(vals);i=np.nanargmax(vals)
            print(n,k,'facets',2+j,'log Omega: best %.8f'%vals[i],'gaps',np.sort(np.round(vals[i]-vals,7)),flush=True)
