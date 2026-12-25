"""Kernel tests that use no Bessel function and no Bessel zero.
1: d=1, method of images, 50 digits.  2: d=3,5, finite-difference radial operators (one per angular degree),
two meshes.  3: two-point inequality in d=1 (images) and d=3 (FD + Legendre)."""
import numpy as np, mpmath as mp
from scipy.linalg import eigh_tridiagonal
from scipy.special import eval_gegenbauer
mp.mp.dps=60
def pi1(t,x,y):  # interval (-1,1), generator d^2/dx^2
    K=int(mp.ceil(mp.sqrt(4*t*150)/4))+2
    f=lambda u: mp.e**(-u*u/(4*t))
    return sum(f(x-y+4*k)-f(x+y+2+4*k) for k in range(-K,K+1))/mp.sqrt(4*mp.pi*t)
R=lambda t,x: pi1(t,x,x)/mp.cos(mp.pi*x/2)**2
for t in ('1e-4','1e-3','1e-2','0.05','0.2','1','3'):
    t=mp.mpf(t); xs=[mp.mpf(k)/200 for k in range(200)]+[1-mp.mpf(10)**-k for k in range(3,9)]
    vals=[R(t,x) for x in xs]; inc=[(vals[i+1]-vals[i])/vals[i] for i in range(len(xs)-1)]
    print("d=1 images t=%s min rel. increment %s, R(0)=%s R(1-)=%s"%(mp.nstr(t,3),mp.nstr(min(inc),3),mp.nstr(vals[0],8),mp.nstr(vals[-1],8)))
    assert min(inc)>0
rng=np.random.default_rng(7); w=mp.inf
for t in (mp.mpf('1e-3'),mp.mpf('1e-2'),mp.mpf('0.1'),mp.mpf(1)):
    for _ in range(150):
        x,y,z=[mp.mpf(float(c)) for c in rng.uniform(-.999,.999,3)]
        if abs(x)>abs(y): x,y=y,x
        if abs(z-y)>abs(z-x): continue
        A=pi1(t,x,z)/mp.cos(mp.pi*x/2); B=pi1(t,y,z)/mp.cos(mp.pi*y/2); w=min(w,(B-A)/B); assert B>=A
print("d=1 two-point ok, min relative gap",mp.nstr(w,3))
def fd(d,t,N):
    h=1/N; r=h*np.arange(1,N); c=[]; nu=d/2-1; lam=None
    for l in range(0,2000):
        mu=nu+l; E,V=eigh_tridiagonal(2/h**2+(mu*mu-.25)/r**2,-np.ones(N-2)/h**2)
        if l==0: lam=E[0]; phi=np.abs(V[:,0])
        keep=(E-lam)*t<50
        if not keep.any(): break
        c.append((V[:,keep],np.exp(-(E[keep]-lam)*t)))
    return r,phi,c
D=lambda d,l: (2*l+d-2)/(d-2)*eval_gegenbauer(l,d/2-1,1.)
for d in (3,5,11):
    for t in (1e-3,1e-2,.05,.3):
        out=[]
        for N in (200,400):
            r,phi,c=fd(d,t,N)
            q=sum(D(d,l)*((V*V)@e) for l,(V,e) in enumerate(c))/phi**2
            out.append((r,q))     # both kernels carry the same factor r^{-(d-1)}/h, which cancels
        r,q=out[0]; q2=out[1][1][1::2]; ext=(4*q2-q)/3
        s=(r>.04)&(r<.999); inc=np.diff(ext[s])/ext[s][:-1]; fq=out[1][1][out[1][0]>.02]; raw=np.diff(fq)/fq[:-1]
        err=np.max(np.abs(q2/ext-1)[s])
        print("d=%d FD t=%g l<%d min rel inc (Richardson) %.2e, raw fine mesh min %.2e, mesh err %.1e, ratio near sphere/centre %.4g"%(d,t,len(c),inc.min(),raw.min(),err,ext[s][-1]/ext[s][0]))
        # small-time comparison: p/phi^2 vs free kernel times half-space factor
        if t<=1e-2:
            k=[np.argmin(abs(r-x)) for x in (.1,.5,.8,.9,.95,.98)]
            # q = p r^{d-1} c / phi_red^2 ; free: (4 pi t)^{-d/2}(1-exp(-delta^2/t))
            f=(1-np.exp(-(1-r)**2/t))*r**(d-1)/fd(d,1.,200)[1]**2
            print("   ext/halfspace-asymptotic at r=.1,.5,.8,.9,.95,.98:",np.round((ext/f)[k]/(ext/f)[k[0]],4))
# two-point in d=3
for t in (5e-3,.05,.3):
    r,phi,c=fd(3,t,200); mn=9
    I=rng.integers(8,199,(6000,3)); v=rng.normal(size=(6000,3,3)); v/=np.linalg.norm(v,axis=2)[...,None]
    v[::2,1]=v[::2,2]+.2*v[::2,1]; v[::2,0]=v[::2,2]+.2*v[::2,0]; v/=np.linalg.norm(v,axis=2)[...,None]
    P=v*r[I][...,None]; sw=I[:,0]>I[:,1]; P[sw,:2]=P[sw,1::-1]; I[sw,:2]=I[sw,1::-1]; v[sw,:2]=v[sw,1::-1]
    ok=np.sum((P[:,2]-P[:,1])**2,1)<=np.sum((P[:,2]-P[:,0])**2,1); I,v=I[ok],v[ok]
    def q(i,k,cs):
        return sum((2*l+1)*eval_gegenbauer(l,.5,cs)*np.einsum('nk,nk,k->n',V[i],V[k],e) for l,(V,e) in enumerate(c))/(phi[i]*phi[k])
    A=q(I[:,0],I[:,2],np.sum(v[:,0]*v[:,2],1)); B=q(I[:,1],I[:,2],np.sum(v[:,1]*v[:,2],1))
    print("d=3 two-point FD t=%g, %d triples, min (B-A)/max|B| = %.2e, min (B-A)/B where B>1e-8max: %.2e"%(t,len(I),((B-A)/B.max()).min(),((B-A)/B)[B>1e-8*B.max()].min()))
