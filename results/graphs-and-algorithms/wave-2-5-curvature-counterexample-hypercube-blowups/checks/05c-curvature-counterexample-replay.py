"""Direct exact Gamma calculus on the proposed 64-vertex counterexample."""
from fractions import Fraction
import sympy as sp

k,m=5,2
G=[(i,j) for i in range(1<<k) for j in range(m)]
adj={v:[u for u in G if v!=u and (u[0]^v[0]).bit_count()<=1] for v in G}
x=(0,0); D=(k+1)*m-1
assert len(G)==64 and all(len(N)==D for N in adj.values())
S1=adj[x]
S2=sorted(set().union(*(set(adj[y]) for y in S1))-{x}-set(S1))
basis=S1+S2
def q(f):
    def lap(u):return sum(f.get(v,0)-f.get(u,0) for v in adj[u])
    def gam(u):return Fraction(sum((f.get(v,0)-f.get(u,0))**2 for v in adj[u]),2)
    return (sum(gam(y)-gam(x) for y in S1)
            -sum((f.get(y,0)-f.get(x,0))*(lap(y)-lap(x)) for y in S1))/2
diag=[q({u:1}) for u in basis]
R=sp.zeros(len(basis))
for i,u in enumerate(basis):
    R[i,i]=diag[i]
    for j in range(i):
        R[i,j]=R[j,i]=(q({u:1,basis[j]:1})-diag[i]-diag[j])/2
# Direct Schur complement and Sylvester check against the proposed bound.
M=R[:D,:D]-R[:D,D:]*R[D:,D:].inv()*R[D:,:D]
T=sp.Rational(1,2)+sp.Rational(D,2*k)
det=[(M-T*sp.eye(D))[:i,:i].det() for i in range(1,D+1)]
assert all(d>0 for d in det)
exact=(21-sp.sqrt(209))/22
rep={2*v/D:mul for v,mul in M.eigenvals().items()}
assert exact in rep and min(rep,key=lambda v:float(v))==exact
assert exact>sp.Rational(16,55)
print('All 11 exact Sylvester minors positive; eigenvalues:',rep)
print('Normalized minimum:',exact,'=',float(exact),'; conjectured upper bound:',sp.Rational(16,55))
