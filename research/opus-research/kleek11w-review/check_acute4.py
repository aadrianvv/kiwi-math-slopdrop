#!/usr/bin/env python3
"""Claim 1(b), n = 4: find a 9-point acute set in E^4 (perturbed 3-cube plus one point), verify it in exact integers,
and verify exactly that x = p_i - p_j is maximal over the set only at p_i and minimal only at p_j."""
import itertools, numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(2)
T=np.array([(i,j,l) for i in range(9) for j,l in itertools.combinations([k for k in range(9) if k!=i],2)])
def mins(P): a=P[T[:,1]]-P[T[:,0]]; b=P[T[:,2]]-P[T[:,0]]; return a,b,(a*b).sum(1)
def f(v,s):
    P=v.reshape(9,4); a,b,d=mins(P); w=np.exp(-s*(d-d.min())); L=d.min()-np.log(w.sum())/s; w/=w.sum()
    G=np.zeros((9,4)); np.add.at(G,T[:,1],w[:,None]*b); np.add.at(G,T[:,2],w[:,None]*a); np.add.at(G,T[:,0],-w[:,None]*(a+b))
    return -L+.01*((P**2).sum()-9)**2*1e-1, (-G+.002*((P**2).sum()-9)*2*P).ravel()
cube=np.array(list(itertools.product((-.5,.5),repeat=3)))
best=None
for t in range(200):
    P=np.zeros((9,4)); P[:8,:3]=cube; P[8,3]=1.; P+=.05*rng.normal(size=P.shape); v=P.ravel()
    for s in (30,100,300,1000,3000): v=minimize(f,v,args=(s,),jac=True,method="L-BFGS-B",options={"maxiter":400}).x
    m=mins(v.reshape(9,4))[2].min()
    if best is None or m>best[0]: best=(m,v)
    if m>2e-3: break
Z=[[int(round(1000*c)) for c in r] for r in best[1].reshape(9,4)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b)); sub=lambda a,b:[x-y for x,y in zip(a,b)]
ok=all(dot(sub(Z[j],Z[i]),sub(Z[l],Z[i]))>0 for i,j,l in T)
opp=all(all(dot(sub(Z[i],Z[j]),Z[l])<dot(sub(Z[i],Z[j]),Z[i]) for l in range(9) if l!=i) and
        all(dot(sub(Z[i],Z[j]),Z[l])>dot(sub(Z[i],Z[j]),Z[j]) for l in range(9) if l!=j) for i in range(9) for j in range(9) if i!=j)
print("tries",t+1,"min dot",best[0]); print(Z); print("9 points acute in E^4 (exact):",ok," strictly antipodal (exact):",opp, " 9 > 2n-1 = 7")
