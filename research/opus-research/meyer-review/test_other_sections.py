"""Independent tests of Sections 1, 2, 4, 5 of ../meyer/PROOF.md (floating point / mpmath, not rigorous).
Shares no code with ../meyer/check.py.  Volumes come from vertex enumeration."""
import itertools, math, numpy as np, mpmath as mp
from scipy.spatial import HalfspaceIntersection, ConvexHull
from scipy.special import erf, gammaln
from scipy.integrate import quad
from scipy.stats import norm
rng=np.random.default_rng(7); unit=lambda z: z/np.linalg.norm(z)
def verts(W,h):
    A=np.vstack([W,-W]); return HalfspaceIntersection(np.hstack([A,-np.r_[h,h][:,None]]),np.zeros(W.shape[1])).intersections
def hv(P): return np.ptp(P) if P.shape[1]==1 else ConvexHull(P,qhull_options="QJ").volume
vol=lambda W,h: ConvexHull(verts(W,h)).volume
def basis(u): return np.linalg.svd(u[None])[2][1:]
def areas(W,h):                                   # A_j / |w_j| : facet of {<x,w_j>=h_j}, 0 if lower-dimensional
    P=verts(W,h); out=[]
    for w,t in zip(W,h):
        F=P[abs(P@w-t)<1e-8]@basis(unit(w)).T
        F=np.unique(np.round(F,9),axis=0) if len(F) else F
        out.append(hv(F)/np.linalg.norm(w) if len(F)>=W.shape[1] else 0.)
    return np.array(out)

# S1a: (1) against directly measured oblique projections and sections
e=0
for _ in range(60):
    n=int(rng.integers(2,5)); W=rng.normal(size=(n+4,n)); h=np.ones(n+4); u,v=unit(rng.normal(size=n)),unit(rng.normal(size=n))
    P=verts(W,h); B=basis(u); num=hv((P-np.outer(P@u/(u@v),v))@B.T); hP=hv(P@basis(v).T); e=max(e,abs(num-hP/abs(u@v))/num)
    p=areas(W,h)/vol(W,h); e=max(e,abs(hP-vol(W,h)*(p@abs(W@v)))/hP)      # and formula (2)
print("S1a max rel. error of (1) and (2), n=2..4: %.0e"%e)
# S1b: Fact A, f(0)*sigma for even log-concave families; Zhang integral
r=[]
for a in np.r_[0,np.geomspace(.01,100,60)]:
    for q in (1,1.5,2,4,20):                      # exp(-a|t|^q) on [-1,1]
        f=lambda t: np.exp(-a*t**q); Z=quad(f,0,1,limit=200,points=[min(1,1/(a+1))])[0]; r.append(math.sqrt(quad(lambda t:t*t*f(t),0,1,limit=200,points=[min(1,1/(a+1))])[0]/Z)/(2*Z))
print("S1b f(0)sigma in [%.4f,%.4f], claimed inside [%.4f,%.4f]"%(min(r),max(r),3/16,14**.5))
print("S1c Zhang integral identity, n=2..8:",all(abs(mp.quad(lambda t:n*t**(n-1)*(1-t/n)**n,[0,n])/(mp.mpf(n)**n/mp.binomial(2*n,n))-1)<1e-12 for n in range(2,9)))
z=9
for _ in range(20):
    n=int(rng.integers(2,4)); W=rng.normal(size=(n+4,n)); P=verts(W,np.ones(n+4)); V=ConvexHull(P).volume
    U=rng.normal(size=(1500,n)); U/=np.linalg.norm(U,axis=1)[:,None]; H=np.abs(U@W.T)@areas(W,np.ones(n+4))
    z=min(z,V**(n-1)*np.mean(H**-n)*math.pi**(n/2)/math.gamma(n/2+1)*n**n/math.comb(2*n,n))
print("S1d Zhang: |K|^(n-1)|Pi*K| n^n/C(2n,n) min over random bodies: %.3f (>=1)"%z)

# S2: P4 formula against Monte Carlo (n=2, N=8), and the constants
n,N=2,8; I=2*math.pi*quad(lambda r: r*erf(math.sqrt(n)/r/math.sqrt(2))**N,0,np.inf)[0]
print("S2a E V(1), n=2, N=8: Monte Carlo %.3f, formula %.3f"%(np.mean([vol(rng.normal(size=(N,n))/math.sqrt(n),np.ones(N)) for _ in range(6000)]),I))
mp.mp.dps=40; c1=mp.sqrt(mp.pi/2)/(4*mp.e); rho=c1*mp.e**-4/mp.sqrt(2*mp.pi*mp.e)
tail=mp.erfc(1/rho/mp.sqrt(2)); lnC=mp.log(2*mp.log(1/rho))-mp.log(tail)            # (1-tail)^(C-2) <= rho^2
print("S2b rho=%s, ln C ~ %s"%(mp.nstr(rho,5),mp.nstr(lnC,8)))
# exponents (per n) of the failure probabilities / inequalities, evaluated with logs since C is huge
lnB=lnC/2+mp.log1p(2*mp.e**(-lnC/2)); lneta=-5-lnB-2*lnC
p3=(2+2*lneta-mp.log(4))+(mp.log(12)+lnB-lneta)+2*(1+lnC-mp.log(2))
k=mp.mpf(1)/64; lnkap=-lnC-mp.log(128*(lnC+10)); kapC=mp.e**(lnkap+lnC)
print("S2c P3 exponent %s (<=-1); an admissible kappa: kappa*C=%s<=1/16, kappa*C*ln(e/kappa)=%s<=1/64"%(mp.nstr(p3,6),mp.nstr(kapC,3),mp.nstr(kapC*(1-lnkap),4)))
def chain(C):                                    # Section 4(b) for a given C, per n, log scale: must be >= ln c1
    T=math.sqrt(2*math.log(C)); return .5*math.log(math.pi/2)+2*math.log(1-2*norm.sf(1))+(C-2)*math.log1p(-2*norm.sf(1+T))-float(mp.log(c1))
print("S2d min over C of [4(b) exponent - ln c1]: %.4f (>=0)"%min(chain(C) for C in [2,3,4,5,7,10,100,1e4,1e8,1e15]))
print("S2e E exp(-l|Z|)*l <= 1:",all(2*mp.exp(mp.mpf(l)**2/2)*mp.erfc(l/mp.sqrt(2))/2*l<=1 for l in (.01,.1,1,3,10,50)))

# S4: psi(T) <= psi(0)+2T sum_D p_j, concavity, one-sided slope; includes redundant and touching strips
bad=9e9; con=-9e9; sl=-9e9
def one(W,D):
    global bad,con,sl
    N=len(W); h=lambda t: 1+t*D; psi=lambda t: math.log(vol(W,h(t))); S=2*(D@areas(W,np.ones(N)))/vol(W,np.ones(N)); p0=psi(0)
    for T in (.01,.1,.5,1,3,10,100): bad=min(bad,p0+T*S-psi(T))
    t=np.sort(rng.exponential(2,3)); con=max(con,(psi(t[0])*(t[2]-t[1])+psi(t[2])*(t[1]-t[0]))/(t[2]-t[0])-psi(t[1])); sl=max(sl,(psi(1e-6)-p0)/1e-6-S)
for _ in range(300):
    n=int(rng.integers(2,5)); N=n+int(rng.integers(1,6)); one(rng.normal(size=(N,n))*np.exp(rng.normal(size=(N,1))),rng.permutation(np.r_[np.ones(N//2),np.zeros(N-N//2)]))
sq=np.eye(2)
for extra in ([.5,.5],[.5+1e-9,.5],[.4,.4],[1,1e-6]):                    # touching a vertex, just cutting, redundant, near-parallel
    W=np.vstack([sq,extra]); [one(W,np.array(D,float)) for D in itertools.product([0,1],repeat=3) if any(D)]
cu=np.vstack([np.eye(3),np.ones(3)/3,[.5,.5,0]]); [one(cu,np.array(D,float)) for D in itertools.product([0,1],repeat=5) if any(D)]
print("S4a min of psi(0)+T*2sum p_j-psi(T): %.1e (>=0); max concavity violation %.1e; max (difference quotient - slope bound) %.1e"%(bad,con,sl))
w=9
for _ in range(200):                             # Sidak, planar Gaussian, by angular integration
    W=rng.normal(size=(int(rng.integers(2,7)),2)); th=np.linspace(0,2*np.pi,20001)[:-1]
    R=1/np.max(abs(np.c_[np.cos(th),np.sin(th)]@W.T),axis=1); w=min(w,np.mean(1-np.exp(-R*R/2))/np.prod(erf(1/np.linalg.norm(W,axis=1)/math.sqrt(2))))
print("S4b Sidak ratio min %.6f (>=1)"%w)

# Priority remark: I x L has all shadows >= c sqrt(n)|K|^((n-1)/n) whenever L does, yet R(I x L)=1
W=np.vstack([[1,0,0],np.c_[np.zeros(6),rng.normal(size=(6,2))]]); P=verts(W,np.ones(7)); u=np.eye(3)[0]
F=P[P[:,0]>0][:,1:]; print("S5 I x L: projection/section along e1 = %.12f"%(hv(P[:,1:])/hv(F)))
