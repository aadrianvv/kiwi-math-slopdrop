import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from multistart_product import *
from scipy.optimize import nnls
def kkt(lf,A,x):
    g=lf(x)[1]; B=(A*np.exp(x)).T; act=(A@np.exp(x))>1-1e-6
    l,res=nnls(B[:,act],g); return res/np.linalg.norm(g)
rng=np.random.default_rng(3)
for n,k in((4,2),(5,2),(8,4),(12,4)):
    for t in range(4):
        j=0 if t==0 else rng.integers(1,4)
        a=np.concatenate([[0,np.pi/2],np.sort(rng.uniform(.1,1.47,j))]); off=[1,1]+[max(np.cos(v),np.sin(v))+ rng.uniform(.02,.95)*(np.cos(v)+np.sin(v)-max(np.cos(v),np.sin(v))) for v in a[2:]]
        lf,A=problem(n,k,a,off); M=A.shape[1]; phi=np.linspace(0,1,M); out=[]
        for s in range(8):
            x0=sum(rng.normal(0,2.0)*np.cos(np.pi*i*phi) for i in range(1,5))
            v,x=solve(lf,A,x0); k0=kkt(lf,A,x) if v==v else np.nan
            for rep in range(12):                      # restart until stationary
                if v==v and kkt(lf,A,x)<1e-4: break
                x=np.clip(np.nan_to_num(x),-8,8)+rng.normal(0,.05,M); v,x=solve(lf,A,x)
            out.append((v,k0,kkt(lf,A,x) if v==v else np.nan,x.min()))
        b=np.nanmax([o[0] for o in out]); print(n,k,j+2,['%.1e/%.0e/%.0e/%.0f'%(b-o[0],*o[1:]) for o in out],flush=True)
