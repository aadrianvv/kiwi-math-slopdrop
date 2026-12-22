"""Floating-point tests written by the referee (exploration only; independent of the author's code)."""
import numpy as np, sys
from math import factorial, sqrt
from itertools import product
from scipy.spatial import ConvexHull
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 11)

def mom(X):
    """volume, centroid, second moment matrix (about 0) of conv X"""
    n=X.shape[1]; H=ConvexHull(X,qhull_options='Qt'); o=X[H.vertices].mean(0)
    T=X[H.simplices]-o; d=np.abs(np.linalg.det(T))/factorial(n); V=d.sum(); s=T.sum(1)
    c=d@s/(n+1)/V
    M=(np.einsum('k,kai,kaj->ij',d,T,T)+np.einsum('k,ki,kj->ij',d,s,s))/((n+1)*(n+2))
    return V,c+o,M+V*(np.outer(o,c)+np.outer(c,o)+np.outer(o,o))
def F(X):                       # 2n log L_K
    V,c,M=mom(X); return np.linalg.slogdet(M/V-np.outer(c,c))[1]-2*np.log(V)
def fromH(A,h):                 # {Ax<=h}, h>0, via the polar body
    Y=A/h[:,None]; H=ConvexHull(Y,qhull_options='Qt'); return -H.equations[:,:-1]/H.equations[:,-1:]
def cube(n): return np.array(list(product((-1,1),repeat=n)),float)
def simplex(n):
    E=np.eye(n+1)-1/(n+1); return E@np.linalg.svd(E)[2][:n].T
def between(X,rho,sym):
    """random body with rho*X subset K subset X (X vertices, centroid 0): hull of rho*X and random points of X, or random cuts"""
    n=X.shape[1]
    if rng.random()<.5:
        w=rng.dirichlet(np.full(len(X),rng.choice([.05,.3,1])),rng.integers(1,12)); p=w@X; p/=0+np.maximum(1e-9,gauge(X,p))[:,None]
        p*=rng.uniform(rho,1,(len(p),1))**rng.integers(0,2)
        if sym: p=np.vstack([p,-p])
        return np.vstack([rho*X,p])
    H=ConvexHull(X).equations; A=H[:,:-1]; h=-H[:,-1]
    U=rng.normal(size=(rng.integers(1,8),n)); 
    if rng.random()<.5: U=np.sign(U)*rng.integers(0,2,U.shape)+1e-3*U
    s=(U@X.T).max(1); hh=s*(1-(1-rho)*rng.uniform(0,1,len(U))**rng.integers(0,2))
    if sym: U=np.vstack([U,-U]); hh=np.r_[hh,hh]
    return fromH(np.vstack([A,U]),np.r_[h,hh])
def gauge(X,p):
    H=ConvexHull(X).equations; return (p@H[:,:-1].T/-H[:,-1]).max(1)

print('--- Theorems 1, 2: max of 2n log(L_K/L_P) over random bodies (should be <= 0 up to 1e-12)')
for n in (2,3,4):
    d1=4/((n+3)*((n+2)**2+2)); e1=d1/(2*n*n); assert abs(e1-2/(n*n*(n+3)*((n+2)**2+2)))<1e-15
    d2=4/((n+3)*(n*n+2*n+2)); e2=d2/(2*n*(2*n+1))
    for nm,X,eta,sym in (('cube',cube(n),e1,1),('simplex',simplex(n),e2,0)):
        f0=F(X)
        for mult in (1,20,100):
            v=[F(between(X,1/(1+mult*eta),sym))-f0 for _ in range(1500 if n<4 else 500)]
            print(f'{nm} n={n} eta={eta:.3e} x{mult}: max {max(v):.3e} median {np.median(v):.3e}')

print('--- criterion: Q=[-1,1]^n (scaled), facet centres in K, Q subset (1+delta)K; min of int_{Q-K}(|x|^2-(n+2))/|Q-K|')
for n in (3,4):
    dn=4/((n+3)*((n+2)**2+2)); C=cube(n)*sqrt(3)
    for dl in (dn,.1,.5,2.):
        m=9
        for _ in range(500):
            X=np.vstack([between(C,1/(1+dl),1),sqrt(3)*np.eye(n),-sqrt(3)*np.eye(n)])
            V,_,M=mom(X); V0=(2*sqrt(3))**n
            if V0-V>1e-7*V0: m=min(m,(n*V0-np.trace(M))/(V0-V)-(n+2))
        print(f'n={n} delta={dl:.4f}: min {m:.4f}   (kappa=2/(n+2)={2/(n+2):.4f})')

print('--- Theorem 3: random symmetric polytopes in R^3 with 6 or 8 facets, 6 log(L_K/L_cube)')
f0=F(cube(3)); v6=[];v8=[]
for _ in range(1500):
    A=rng.normal(size=(3,3))+2*np.eye(3)*rng.integers(0,2); v6.append(F(fromH(np.vstack([A,-A]),np.ones(6)))-f0)
for _ in range(20000):
    b=rng.uniform(0,1,3)**rng.choice([.1,.5,1,3]); a=np.vstack([np.eye(3),b*rng.choice([-1,1],3)*rng.choice([1,rng.uniform(.3,4)])])
    X=fromH(np.vstack([a,-a]),np.ones(8)); v8.append(F(X)-f0)
print('6 facets: max |.|',np.abs(v6).max(),'; 8 facets: max',max(v8),' octahedron',6*np.log(.995278)," exact",np.log(243/250))

print('--- Theorem 4: perturbations of the octahedron, 6 log(L_K/L_O)')
O=np.vstack([np.eye(3),-np.eye(3)]); fO=F(O); a0=np.array([[1,1,1],[1,1,-1],[1,-1,1],[-1,1,1.]])
for eps in (1e-3,1e-2,5e-2,.1,.15):
    best=-9
    for _ in range(3000):
        t=rng.integers(3)
        if t==0: p=O[:3]+eps*rng.normal(size=(3,3)); p=np.vstack([p]+[O[i%3]*1+eps*rng.normal(size=3) for i in range(rng.integers(0,7))]); X=np.vstack([p,-p])
        elif t==1: X=between(O,1/(1+eps),1)
        else:
            a=a0+eps*rng.normal(size=(4,3)); U=rng.normal(size=(rng.integers(0,6),3)); U/=np.abs(U).max(1,keepdims=True) if len(U) else 1; U*=1+eps*rng.uniform(-1,1,(len(U),1))
            a=np.vstack([a,U]); X=fromH(np.vstack([a,-a]),np.ones(2*len(a)))
        best=max(best,F(X)-fO)
    print(f'eps={eps}: max {best:.3e}')

print('--- Lemma 3, d=2: LP minimum of E[G|z|^2]/(m E G) over all discrete convex G>=0, G(0)=0 (bound 1.2)')
for nm in ('square','triangle'):
    k=6
    if nm=='square': P=np.array([(i,j) for i in range(-k,k+1) for j in range(-k,k+1)],float)/k; w=np.array([(1 if abs(x)<1 else .5)*(1 if abs(y)<1 else .5) for x,y in P])
    else:
        S=simplex(2); kk=12; I=[(i,j,kk-i-j) for i in range(kk+1) for j in range(kk+1-i)]; P=np.array(I)/kk@S
        w=np.array([{0:1,1:.5,2:1/6}[sum(x==0 for x in t)] for t in I])   # weights of the piecewise linear quadrature
    N=len(P); w=w/w.sum(); q=(P**2).sum(1); m=w@q; z=int(np.argmin(q)); assert q[z]<1e-20
    r=[];c=[];d=[];ct=0             # G_j >= G_i + g_i.(P_j-P_i); variables G, g
    for i in range(N):
        for j in range(N):
            if i!=j:
                D=P[j]-P[i]; r+=[ct]*4; c+=[i,j,N+2*i,N+2*i+1]; d+=[1,-1,D[0],D[1]]; ct+=1
    A=coo_matrix((d,(r,c)),shape=(ct,3*N)).tocsr()
    bd=[(0,0) if i==z else (0,None) for i in range(N)]+[(None,None)]*(2*N)
    s=linprog(np.r_[w*q/m,np.zeros(2*N)],A_ub=A,b_ub=np.zeros(ct),A_eq=np.r_[w,np.zeros(2*N)][None],b_eq=[1],bounds=bd,method='highs')
    g=gauge(P[ConvexHull(P).vertices],P); print(nm,'LP min',round(s.fun,5),' gauge function on the same grid',round((w*q)@g/m/(w@g),5))
print('--- Lemma 3, d=3,4: Monte Carlo with G = max of random linear forms / one-sided spikes at vertices, edges, facets')
for d in (3,4):
    for nm,X in (('cube',cube(d)),('simplex',simplex(d))):
        Z=rng.uniform(-1,1,(200000,d)) if nm=='cube' else rng.dirichlet(np.ones(d+1),200000)@X
        q=(Z**2).sum(1); m=q.mean(); H=ConvexHull(X).equations; Y=Z@(H[:,:-1]/-H[:,-1:]).T; best=9; g=Y.max(1)
        for _ in range(150):
            J=rng.integers(1,Y.shape[1]+1); C=rng.dirichlet(np.ones(Y.shape[1])*rng.choice([.1,1]),J); L=np.maximum(0,Y@C.T-rng.choice([0,.3,.8])*rng.uniform(0,1,J)); G=L.max(1)
            if G.mean()>1e-3: best=min(best,(G*q).mean()/m/G.mean())
        print(nm,d,'min',round(best,4),'gauge',round((g*q).mean()/m/g.mean(),4),'bound',round(1+2/(d*(d+3)),4))
