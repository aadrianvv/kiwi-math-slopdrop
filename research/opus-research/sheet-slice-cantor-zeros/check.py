# check V(a,b) minimised over b  >= c * H(a), uniformly in r (cases Z: one time per point, Y: two)
import numpy as np
rng=np.random.default_rng(1)
def ip(f,g):  # f,g lists of (coef,s,t): cov of sum coef*W(s,t)
    return sum(a*b*min(s,S)*min(t,T) for a,s,t in f for b,S,T in g)
def D(s1,ts,s,par): # X(s1,ts)-X(s,par)
    if len(ts)==1: return [(1,s1,ts[0]),(-1,s,par[0])]
    return [(1,s1,ts[1]),(-1,s1,ts[0]),(-1,s,par[1]),(1,s,par[0])]
for ell in (1,2):
  par=[(1.0,),(1.7,)] if ell==1 else [(1.0,1.8),(1.4,2.3)]
  s=1.0
  for r in (1e-1/3,1e-2,1e-3,1e-4):
    worst=1e9; wdet=1e9
    for _ in range(1500):
      lo=[1,1,4]; pi=[0,1,0]
      def pt(): return s+r*rng.uniform(1,2),[tuple(t+r*(l+rng.random()) for t in par[q]) for l,q in zip(lo,pi)]
      s1,A=pt(); sc=10**rng.uniform(-4,0); 
      s2=s1+ (rng.uniform(-1,1))*sc*r; s2=min(max(s2,s+r),s+2*r)
      B=[]
      for tt,l,q in zip(A,lo,pi):
        sc2=10**rng.uniform(-4,0)
        B.append(tuple(min(max(x+sc2*r*rng.uniform(-1,1),p+l*r),p+(l+1)*r) for x,p in zip(tt,par[q])))
      f=[D(s1,A[i],s,par[pi[i]]) for i in range(3)]; g=[D(s2,B[i],s,par[pi[i]]) for i in range(3)]
      S11=np.array([[ip(x,y) for y in f] for x in f])/r; S22=np.array([[ip(x,y) for y in g] for x in g])/r; S21=np.array([[ip(x,y) for y in f] for x in g])/r
      C=S22-S21@np.linalg.solve(S11,S21.T)
      ds=abs(s2-s1)/r; dt=[sum(abs(x-y) for x,y in zip(A[i],B[i]))/r for i in range(3)]
      H=np.diag(dt)+ds*np.array([[1,0,1],[0,1,0],[1,0,1.]])
      if min(dt)<1e-7 or ds<1e-7: continue
      L=np.linalg.cholesky(H); Li=np.linalg.inv(L)
      worst=min(worst,np.linalg.eigvalsh(Li@C@Li.T)[0])
    print(ell,r,'min gen. eigenvalue',worst)
