import numpy as np, sys
from scipy.spatial import HalfspaceIntersection, ConvexHull
from scipy.optimize import minimize
def poly(A):
    n=A.shape[1]
    H=np.vstack([np.hstack([A,-np.ones((len(A),1))]),np.hstack([-np.eye(n),np.zeros((n,1))])])
    r=0.5/ (A.sum(1).max()+1e-9)
    hs=HalfspaceIntersection(H,np.full(n,r)); return hs.intersections
def moments(A):
    """V, N_i, grads wrt A"""
    n=A.shape[1]
    P=poly(A); P=np.unique(np.round(P,12),axis=0); hull=ConvexHull(P,qhull_options='QJ' if 0 else 'Qt')
    V=0;N=np.zeros(n);dV=np.zeros_like(A);dN=np.zeros((n,)+A.shape)
    from math import factorial
    for s,eq in zip(hull.simplices,hull.equations):
        T=P[s]; # simplex facet; n verts
        if np.all(eq[:n]<=1e-9) : continue
        vol=abs(np.linalg.det(T))/factorial(n); 
        # cone simplex 0,T : E x_i^2 = (sum v_i^2+(sum v_i)^2)/((n+1)(n+2))
        N+=vol*((T**2).sum(0)+T.sum(0)**2)/((n+1)*(n+2)); V+=vol
        # which facet
        j=np.argmin(np.abs(A@T.T-1).max(1))
        # dS/|a| = n*vol (since h*S/n=vol,h=1/|a|)
        w=n*vol
        m1=T.mean(0)
        dV[j]-=w*m1
        # int x_i^2 x_k over simplex (n verts, dim n-1): E[x_i^2 x_k]
        # moments of Dirichlet(1^n): E[l_a l_b l_c]= perm/(n(n+1)(n+2))
        S1=T.sum(0);S2=T.T@T
        for i in range(n):
            # E x_i x_i x_k = (S1i^2 S1k + S1k S2ii + 2 S1i S2ik + 2 S3iik)/(n(n+1)(n+2))
            S3=(T[:,i]**2)@T
            dN[i,j]-=w*(S1[i]**2*S1+S1*S2[i,i]+2*S1[i]*S2[i]+2*S3)/(n*(n+1)*(n+2))
    return V,N,dV,dN
def F(A):
    n=A.shape[1]
    V,N,dV,dN=moments(A)
    f=np.log(3*N).sum()-(n+2)*np.log(V)
    g=(dN/N[:,None,None]).sum(0)-(n+2)*dV/V
    return f,g
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[3])); n=int(sys.argv[1]);m=int(sys.argv[2])
    A=np.abs(rng.normal(size=(m,n))); f,g=F(A)
    G=np.zeros_like(A)
    for i in range(m):
        for j in range(n):
            B=A.copy();B[i,j]+=1e-6;C=A.copy();C[i,j]-=1e-6;G[i,j]=(F(B)[0]-F(C)[0])/2e-6
    print("gradcheck",abs(G-g).max(),abs(g).max())
    for t in range(int(sys.argv[4])):
        A=np.abs(rng.normal(size=(m,n)))*(rng.random((m,n))>0.35)
        A=np.vstack([A,np.eye(n)*rng.uniform(.3,1.2,size=(n,1))])
        def fun(x):
            B=(x.reshape(-1,n))
            try: f,g=F(np.maximum(B,0))
            except Exception as e: return 1e3,np.zeros_like(x)
            return -f,-g.ravel()
        best=None
        x=A.ravel()
        for rep in range(6):
            r=minimize(fun,x,jac=True,method='L-BFGS-B',bounds=[(0,None)]*A.size,options=dict(maxiter=400))
            x=r.x*(1+1e-3*rng.normal(size=r.x.shape)*(r.x>0))+ 1e-4*np.abs(rng.normal(size=r.x.shape))
        B=r.x.reshape(-1,n)
        V,N,dV,dN=moments(B); act=np.abs(dV).max(1)>1e-3*V
        B=B*np.sqrt(3*N/V); 
        print(t,"F=%.6f"%(-r.fun)); print(np.round(B[act],3).tolist())
