import numpy as np, sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import verify_eight_facets as E, sympy as sp
from search import moments,F
rng=np.random.default_rng(0)
# 1. moment formulas of both regimes against direct polytope integration
sI,NI=E.build(E.simp); sII,NII=E.build(E.frus)
fI=sp.lambdify((E.p,E.q,E.r),[sI,NI]); fII=sp.lambdify((E.p,E.q,E.l),[sII,NII])
cnt=[0,0];err=0
while min(cnt)<40:
    b=np.sort(rng.uniform(0,1,3))[::-1]; t=b.sum()-1
    if t<=.02: continue
    vol,M=moments(np.vstack([np.eye(3),b]))
    if t<=2*b[2]: s,N=fI(*(t/b)); cnt[0]+=1
    else: s,N=fII(t/b[0],t/b[1],1-2*b[2]/t); cnt[1]+=1
    err=max(err,abs(vol/8-1+s),abs(np.array(N,float)-3*M/8).max())
print('regimes checked',cnt,'max error',err)
# 2. facet lemma, d=2,3: E[G|z|^2]>=(1+2/(d(d+3))) m E[G] for random G=max of linear forms, 0
def simplex_pts(d,k):
    w=rng.dirichlet(np.ones(d+1),k); A=np.eye(d+1)-1/(d+1); return (w@A)
for d in (2,3):
    for name,Z in (('cube',rng.uniform(-1,1,(400000,d))),('simplex',simplex_pts(d,400000))):
        q=(Z**2).sum(1); m=q.mean(); best=9
        for _ in range(60):
            G=np.zeros(len(Z))
            for _ in range(rng.integers(1,6)):
                a=rng.normal(size=Z.shape[1]); v=Z@a; G=np.maximum(G,v-rng.uniform(0,1)*np.abs(v).max()*.9)
            G2=np.abs(Z@rng.normal(size=Z.shape[1])); 
            for H in (G,G2,np.maximum(G,G2)): best=min(best,(H*q).mean()/m/H.mean())
        print(name,d,'min ratio',best,'bound',1+2/(d*(d+3)))
# 3. local maximality of cube and octahedron under random small perturbations with extra facets
O=np.array([[1,1,1],[1,1,-1],[1,-1,1],[-1,1,1.]])
for nm,P in (('cube3',np.eye(3)),('octa',O),('cube4',np.eye(4))):
    n=P.shape[1]; F0=F(P); best=-9
    Pv=P
    for k in range(3000):
        e=10**rng.uniform(-3,-1); V=P+e*rng.normal(size=P.shape)
        # extra facets: support function of P in random direction times (1-small)
        U=rng.normal(size=(rng.integers(0,5),n))
        if nm=='octa': h=np.abs(U).max(1) if len(U) else np.zeros(0)
        else: h=np.abs(U).sum(1)
        W=np.vstack([V]+([U/h[:,None]/(1-e*rng.uniform(0,1,len(U)))[:,None]] if len(U) else []))
        best=max(best,F(W)-F0)
    print(nm,'max F-F0 over perturbations',best)
# 4. named values L relative to the cube
def ratio(V): n=V.shape[1]; return float(np.exp((F(V)+n*np.log(12))/(2*n)))
from itertools import product
c4=np.array([v for v in product((-1,1),repeat=4) if v[0]>0],float)
c24=np.array([np.eye(4)[i]+s*np.eye(4)[j] for i in range(4) for j in range(i) for s in(1,-1)])
g=(1+5**.5)/2
ico=np.array([[0,1,g],[0,1,-g],[1,g,0],[1,-g,0],[g,0,1],[-g,0,1]])
print('L/L_cube: octa',ratio(O),'cross4',ratio(c4),'24cell',ratio(c24),'dodeca',ratio(ico),'cubocta',ratio(np.vstack([np.eye(3),O/2])),'5slab n=4',ratio(np.vstack([np.eye(4),np.ones(4)])))
