"""Floating-point sanity check (not part of the proof).
For fixed inradius r (diameter 1) and tangent triangle T, max perimeter of a convex K in T with diameter <=1 is a linear programme in
the support function (LP over circumscribed polygons, so the LP value slightly EXCEEDS the true value, error O(1/N^2)).
We maximise over a grid of triangles plus local refinement and compare with U(r)."""
import numpy as np
from scipy.optimize import linprog, minimize, brentq
from scipy.sparse import coo_matrix
f=lambda a:a-np.sin(a)
def U(r):
    s=np.pi-2*f(np.arccos(2*r)); q=3**.5/6
    if r<=q: return max(s,2+brentq(lambda b:b/2*np.sqrt((2-b)/(2+b))-r,1e-9,1))
    return np.pi-6*f(np.arccos(min(1,r+1/3**.5)))
def lp(r,phis,N):
    M=N//2; b=np.pi*np.arange(M)/M
    for p in np.mod(phis,np.pi):
        k=int(round(p/np.pi*M)); 
        if k==M: k=0; p-=np.pi
        b[k]=p
    b=np.sort(b); th=np.r_[b,b+np.pi]; d=np.diff(np.r_[th,th[0]+2*np.pi]); dm=np.roll(d,1); I=np.arange(N); J=np.arange(M)
    A=coo_matrix((np.r_[-np.sin(d)*20,-np.sin(dm)*20,np.sin(d+dm)*20,np.ones(2*M)],(np.r_[I,I,I,N+J,N+J],np.r_[(I-1)%N,(I+1)%N,I,J,J+M])),shape=(N+M,N)).tocsr()
    ub=[None]*N
    for p in phis: ub[int(np.argmin(np.abs(np.angle(np.exp(1j*(th-p))))))]=r
    c=np.tan(d/2)+np.tan(dm/2)
    return -linprog(-c,A_ub=A,b_ub=np.r_[np.zeros(N),np.ones(M)],bounds=[(None,u) for u in ub],method='highs').fun
def val(r,A,B,N): return lp(r,[0,np.pi-A,2*np.pi-A-B],N) if min(A,B,np.pi-A-B)>.015 else -1
def strip(r,N): return lp(r,[0,np.pi],N)
print("  r     best triangle LP (N=480) | strip LP (N=480) |  U(r)  | max LP - U   angles of T")
for r in (.05,.12,.2,.25,.262,.2636,.266,.275,.2886,.29,.31,.34,.38,.41):
    L=sorted(((val(r,A,B,80),A,B) for A in np.linspace(.1,1.047,12) for B in np.linspace(A,(np.pi-A)/2,8)),reverse=True)[:6]
    best=(-1,)
    for s0 in (L[0],L[-1]):
        R=minimize(lambda x:-val(r,x[0],x[1],160),s0[1:],method='Nelder-Mead',options=dict(maxiter=70,initial_simplex=np.array([s0[1:],np.add(s0[1:],(.03,.01)),np.add(s0[1:],(.01,-.03))])))
        best=max(best,(val(r,*R.x,480),*R.x))
    t=strip(r,480); print("%.4f  %.6f            | %.6f         | %.6f | %+.1e   %.3f %.3f"%(r,best[0],t,U(r),max(best[0],t)-U(r),best[1],best[2]),flush=True)
