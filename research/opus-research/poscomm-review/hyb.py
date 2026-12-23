# hybrid: smooth penalty (bounds, sparse random start, support mask) then SLP polish in the exact norm
import sys,time; from cost import *; from smooth import nrm,exact; from scipy.optimize import minimize
def pen(C,kind,rng,mask):
    n=len(C); idx=mask.ravel(); lev=1.
    x=np.concatenate([(np.diag(rng.random(n)*rng.choice([1,2]))+rng.random((n,n))*rng.choice([.1,.4,1])*(rng.random((n,n))<.5)*mask).ravel() for _ in range(2)])
    lam=np.zeros((n,n)); rho=2.; ub=np.concatenate([idx,idx]); bd=[(0,None if u else 0) for u in ub]; x=x*ub
    mu=1e-2
    for outer in range(12):
        def f(x):
            A=x[:n*n].reshape(n,n);B=x[n*n:].reshape(n,n);R=A@B-B@A-C; na,ga=nrm(A,kind); nb,gb=nrm(B,kind); Y=lam+rho*R
            return .5*mu*(na*na+nb*nb)+(lam*R).sum()+.5*rho*(R*R).sum(),np.concatenate([(mu*na*ga+Y@B.T-B.T@Y).ravel(),(mu*nb*gb+A.T@Y-Y@A.T).ravel()])
        x=minimize(f,x,jac=True,method='L-BFGS-B',bounds=bd,options=dict(maxiter=300,maxfun=400)).x
        A=x[:n*n].reshape(n,n);B=x[n*n:].reshape(n,n);R=A@B-B@A-C; lam=lam+rho*R; rho=min(rho*1.5,50)
    return A,B,np.abs(R).max()
def go(nm,C,kind,rng,starts,tri=False):
    n=len(C); t=time.time(); G=np.eye(n) if kind=='linf' else np.ones((1,n)); mask=np.triu(np.ones((n,n))) if tri else np.ones((n,n))
    c0=exact(C,kind); C=C/c0; L=[]
    for _ in range(starts):
        A,B,r=pen(C,kind,rng,mask); L.append((exact(A,kind)*exact(B,kind)+100*r,r,A,B))
    L.sort(key=lambda z:z[0]); raw=[(round(z[0]-100*z[1],3),float('%.0e'%z[1])) for z in L[:3]]; best=None
    if kind!='l2':
        for z in L[:4]:
            s=np.sqrt(exact(z[3],kind)/max(exact(z[2],kind),1e-9))
            c,A,B=slp(C,G,rng,iters=80,init=(z[2]*s,z[3]/s))
            if c[3]<1e-6 and (best is None or c[1]*c[2]<best): best=c[1]*c[2]
    print(nm,kind,"n",n,"tri" if tri else "full","penalty(best cost,resid)",raw,"polished",best and round(best,4),"%.0fs"%(time.time()-t),flush=True)
if __name__=="__main__":
    rng=np.random.default_rng(11)
    if sys.argv[1]=="paths":
        for n in (3,4,5,6,8,10,12,16):
            for k in ('linf','l1','l2'): go("path",path(n),k,rng,12,True)
    else:
        for nm,o in [("cycle5",cyc(5)),("cycle7",cyc(7)),("cycle9",cyc(9)),("tree7",tree(3)),("tree15",tree(4))]:
            for k in ('linf','l1','l2'): go(nm,o,k,rng,12)
