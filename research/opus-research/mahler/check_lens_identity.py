"""Floating-point sanity check (NOT a proof) of the feasible-simplex step in the
2026 proof of the symmetric Mahler inequality.  For strip bodies
A={|b_i X|<=1} with polar C=conv{+-b_i} it estimates, by two independent
Monte Carlo routes,
  S_phase = sum_I P( b_j B_I^{-1}(F(e^{i theta_i})) in lens for all j )
  S_real  = (d!/4^d) * int_A |Sigma_X| dX      (sum over feasible (I,eps))
and compares them with 1 and with the normalised volume product
R = d!/4^d |A||C|.  The proof claims 1 <= S_phase = S_real <= R."""
import itertools, math, numpy as np
from scipy.spatial import ConvexHull, HalfspaceIntersection
rng=np.random.default_rng(1)
# lambda(t)=(2/pi) int_{|t|}^1 arctanh(sin(pi u/2)) du = (2/pi) int_0^{1-|t|} log cot(pi s/4) ds
s=np.linspace(0,1,400001); ds=s[1]-s[0]; m=(s[1:]+s[:-1])/2
# integrate log cot = -log s + smooth, singular part exactly
smooth=np.log(1/np.tan(np.pi*m/4))+np.log(m)
G=np.concatenate([[0],np.cumsum(smooth)*ds])
with np.errstate(divide='ignore',invalid='ignore'):
    sing=np.where(s>0,s-s*np.log(np.where(s>0,s,1)),0)
tab=(2/np.pi)*(G+sing)
lam=lambda t: np.interp(1-np.abs(t),s,tab)
F1=8/np.pi**2*sum((-1)**j/(2*j+1)**2 for j in range(200000))
print("lambda(0)=%.8f  F(1)=%.8f"%(lam(0.),F1))
def run(b,N,tag):
    m_,d=b.shape; pts=np.vstack([b,-b])
    C=ConvexHull(pts).volume
    A=ConvexHull(HalfspaceIntersection(np.hstack([pts,-np.ones((2*m_,1))]),np.zeros(d)).intersections)
    R=math.factorial(d)/4**d*A.volume*C
    lo,hi=A.points.min(0),A.points.max(0); box=np.prod(hi-lo)
    X=lo+(hi-lo)*rng.random((N,d)); X=X[(np.abs(X@b.T)<=1).all(1)]; L=lam(X@b.T)
    Sp=Sr=0.; eps=1e-9
    for I in itertools.combinations(range(m_),d):
        I=list(I); BI=b[I]; D=abs(np.linalg.det(BI))
        if D<1e-9: continue
        inv=np.linalg.inv(BI); J=[j for j in range(m_) if j not in I]
        T=2*rng.random((N,d))-1; e=rng.choice([-1,1],(N,d)); Y=(e*lam(T))
        t=T@(b[J]@inv).T; v=Y@(b[J]@inv).T
        ok=(np.abs(t)<=1).all(1); ok&=(np.abs(v)<=lam(np.clip(t,-1,1))+eps).all(1)
        Sp+=ok.mean()
        for sg in itertools.product([-1,1],repeat=d):
            v=(np.array(sg)*L[:,I])@(b[J]@inv).T
            Sr+=D/4**d*(np.abs(v)<=L[:,J]+eps).all(1).sum()*box/N
    print("%-22s S_phase=%.4f S_real=%.4f R=%.4f"%(tag,Sp,Sr,R)); return Sp,Sr,R
h=np.array([[1,0],[.5,3**.5/2],[-.5,3**.5/2]])
run(h,400000,"hexagon")
run(np.eye(3),200000,"3-cube")
o=np.array([[1,a,c] for a in(-1,1) for c in(-1,1)],float); run(o,400000,"3-octahedron")
run(np.array([[1,1,0],[1,-1,0],[1,0,1],[1,0,-1],[0,1,1],[0,1,-1]],float),200000,"polar=cuboctahedron")
for k in range(4): run(rng.normal(size=(5,2)),200000,"random d=2 #%d"%k)
for k in range(4): run(rng.normal(size=(6,3)),100000,"random d=3 #%d"%k)
for k in range(2): run(rng.normal(size=(7,4)),60000,"random d=4 #%d"%k)
