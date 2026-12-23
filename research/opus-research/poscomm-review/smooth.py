# penalty/L-BFGS search, A=a^2,B=b^2, norm surrogate then exact norm; graphs of growing size
import sys,time; from cost import *; from scipy.optimize import minimize
def nrm(A,kind):   # value and gradient of a smooth upper surrogate (p-norm aggregation) 
    P=40.
    if kind=='l2':
        S=A.T@A+1e-300*np.eye(len(A)); w,V=np.linalg.eigh(S); w=np.maximum(w,1e-30); m=w.max(); r=(w/m)**20; t=r.sum()
        val=np.sqrt(m)*t**(1/40); G=A@((V*((r/w)*val/t))@V.T); return val,G
    s=A.sum(1) if kind=='linf' else A.sum(0); m=s.max()+1e-300; r=(s/m); t=(r**P).sum(); val=m*t**(1/P); g=(r**(P-1))*t**(1/P-1)
    return val,(np.outer(g,np.ones(len(A))) if kind=='linf' else np.outer(np.ones(len(A)),g))
def exact(A,kind): return np.linalg.norm(A,2) if kind=='l2' else (A.sum(1).max() if kind=='linf' else A.sum(0).max())
def search(C,kind,rng,starts):
    n=len(C); best=(1e9,None); 
    for st in range(starts):
        x=rng.random(2*n*n)*rng.choice([.3,.6,1.]); x[:n*n]+= (np.eye(n)*rng.random(n)).ravel(); x[n*n:]+=(np.eye(n)*rng.random(n)).ravel()
        lam=np.zeros((n,n)); rho=3.
        for outer in range(14):
            def f(x):
                a=x[:n*n].reshape(n,n); b=x[n*n:].reshape(n,n); A=a*a;B=b*b; R=A@B-B@A-C
                na,ga=nrm(A,kind); nb,gb=nrm(B,kind); Y=lam+rho*R
                v=.5*(na*na+nb*nb)+(lam*R).sum()+.5*rho*(R*R).sum()
                gA=na*ga+Y@B.T-B.T@Y; gB=nb*gb+A.T@Y-Y@A.T
                return v,np.concatenate([(gA*2*a).ravel(),(gB*2*b).ravel()])
            r=minimize(f,x,jac=True,method='L-BFGS-B',options=dict(maxiter=400)); x=r.x
            a=x[:n*n].reshape(n,n)**2; b=x[n*n:].reshape(n,n)**2; R=a@b-b@a-C; lam=lam+rho*R; rho=min(rho*2,3000)
            if exact(a,kind)*exact(b,kind)>50: break
        c=exact(a,kind)*exact(b,kind)
        if np.abs(R).max()<1e-5 and c<best[0]: best=(c,(a,b,np.abs(R).max()))
    return best
if __name__=="__main__":
    rng=np.random.default_rng(3); T=time.time(); kinds=sys.argv[2].split(','); st=int(sys.argv[3])
    L=dict(paths=[("path%d"%n,path(n)) for n in (2,3,4,5,6,8,10,12,16,20)],graphs=[("tree3",tree(2)),("tree7",tree(3)),("tree15",tree(4)),("cycle5",cyc(5)),("cycle7",cyc(7)),("cycle9",cyc(9)),("cycle11",cyc(11))])[sys.argv[1]]
    for nm,C in L:
        out=[]
        for k in kinds:
            c,S=search(C/exact(C,k),k,rng,st); out.append("%s %s"%(k,"none" if S is None else "%.4f"%c))
        print(nm,"min cost of C/||C||:",out,"%.0fs"%(time.time()-T),flush=True)
