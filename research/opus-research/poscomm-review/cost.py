# sequential LP search for min ||A|| ||B|| with [A,B]=C0, A,B>=0 in lattice norms ||u||=max_g <g,|u|>
import numpy as np, scipy.sparse as sp, sys, time
from scipy.optimize import linprog
from numpy.linalg import matrix_power as mp
def opnorm(A,G):
    # max_g dualnorm(A^T g); dual norm via LP  min sum l : l G >= phi
    best=0
    P=G@A
    for phi in np.unique(P.round(14),axis=0):
        r=linprog(np.ones(len(G)),A_ub=-G.T,b_ub=-phi,method='highs'); best=max(best,r.fun)
    return best
def slp(C,G,rng,iters=60,init=None):
    n=len(C); ng=len(G); I=np.eye(n)
    if init is None:
        A=rng.random((n,n))*rng.random()*.5+np.diag(rng.random(n)); B=rng.random((n,n))*rng.random()*.5+np.diag(rng.random(n))
    else: A,B=[X.copy() for X in init]
    tr=.5; nv=2*n*n; nl=ng*ng
    def merit(A,B):
        MA,MB=opnorm(A,G),opnorm(B,G); R=np.abs(A@B-B@A-C).sum(); return MA+MB+rho*R,MA,MB,R
    rho=20.
    cur=merit(A,B)
    # static norm constraints: (g A)_j - sum_h l_gh G_hj <=0 ; sum_h l_gh - MA<=0
    GA=sp.kron(sp.csr_matrix(G),sp.identity(n)); LG=sp.kron(sp.identity(ng),sp.csr_matrix(-G.T)); on=sp.kron(sp.identity(ng),np.ones((1,ng)))
    Z=lambda a,b: sp.csr_matrix((a,b))
    # vars: A',B',lA,lB,MA,MB,p,q
    e=n*n
    rows=[sp.hstack([GA,Z(ng*n,e),LG,Z(ng*n,nl),Z(ng*n,2+2*e)]),
          sp.hstack([Z(ng*n,e),GA,Z(ng*n,nl),LG,Z(ng*n,2+2*e)]),
          sp.hstack([Z(ng,2*e),on,Z(ng,nl),-np.ones((ng,1)),Z(ng,1+2*e)]),
          sp.hstack([Z(ng,2*e),Z(ng,nl),on,Z(ng,1),-np.ones((ng,1)),Z(ng,2*e)])]
    Aub=sp.vstack(rows).tocsr(); bub=np.zeros(Aub.shape[0])
    cost=np.concatenate([np.zeros(2*e+2*nl),[1,1],rho*np.ones(2*e)])
    for it in range(iters):
        # A'B+AB'-B'A-BA' = C + [A,B]; vec row-major: XM -> kron(I,M^T); MX -> kron(M,I)
        JA=sp.kron(sp.identity(n),sp.csr_matrix(B.T))-sp.kron(sp.csr_matrix(B),sp.identity(n))
        JB=sp.kron(sp.csr_matrix(A),sp.identity(n))-sp.kron(sp.identity(n),sp.csr_matrix(A.T))
        Aeq=sp.hstack([JA,JB,Z(e,2*nl+2),sp.identity(e),-sp.identity(e)]).tocsr(); beq=(C+A@B-B@A).ravel()
        x0=np.concatenate([A.ravel(),B.ravel()])
        bd=[(max(0,v-tr),v+tr) for v in x0]+[(0,None)]*(2*nl+2+2*e)
        r=linprog(cost,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=bd,method='highs')
        if r.x is None: tr/=2; continue
        A2=r.x[:e].reshape(n,n); B2=r.x[e:2*e].reshape(n,n); new=merit(A2,B2)
        if new[0]<cur[0]-1e-9:
            gain=cur[0]-new[0]; A,B,cur=A2,B2,new; tr=min(tr*1.7,3)
            if gain<1e-5 and new[3]<1e-9: break
        else:
            tr/=3
            if tr<1e-6: break
    return cur,A,B
def adj(n,ed):
    C=np.zeros((n,n)); 
    for a,b in ed: C[a,b]=1
    return C
def orient(col,ed): return [(a,b) if col[a]<col[b] else (b,a) for a,b in ed]
def path(n): return adj(n,[(i,i+1) for i in range(n-1)])
def cyc(n):
    col=[i%2 for i in range(n)]; 
    if n%2: col[-1]=2
    return adj(n,orient(col,[(i,(i+1)%n) for i in range(n)]))
def tree(d):
    n=2**d-1; return adj(n,[((i-1)//2,i) for i in range(1,n)])
def lattice(C0,s,m,L,rng):
    q=len(C0); N=s*m*q; C=np.kron(np.eye(s*m),C0); G=[np.eye(N)]
    base=[]
    for l in range(L):
        v=np.zeros(N)
        for j in range(s): v[(j*m+rng.integers(m))*q+rng.integers(q)]=1
        base.append(v)
    base=np.array(base+list(np.eye(N))); out=[]; X=base
    while X.any(): out.append(X); X=X@C
    G=np.unique(np.vstack(out),axis=0); G=G[G.any(1)]
    keep=[i for i in range(len(G)) if not any(j!=i and (G[j]>=G[i]).all() for j in range(len(G)))]
    return C,G[keep]
def run(name,C,G,tries,rng):
    t=time.time(); best=None; costs=[]
    for k in range(tries):
        c,A,B=slp(C,G,rng)
        if c[3]<1e-7:
            costs.append(c[1]*c[2])
            if best is None or c[1]*c[2]<best: best=c[1]*c[2]
    print(name,"n",len(C),"gens",len(G),"best cost",None if best is None else round(best,4),"feasible",len(costs),"/",tries,"%.0fs"%(time.time()-t),flush=True)
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
    if sys.argv[1]=="small":
        for nm,C in [("path%d"%n,path(n)) for n in (2,3,4,5,6,8)]+[("tree%d"%d,tree(d)) for d in (2,3)]+[("cycle%d"%n,cyc(n)) for n in (5,7,9)]:
            n=len(C)
            run(nm+" linf",C,np.eye(n),6,rng); run(nm+" l1",C,np.ones((1,n)),6,rng)
            C1,G=lattice(C,1,1,1,rng); run(nm+" E(F) one copy",C1,G,6,rng)
