"""Independent verification of a stored pair: from the gauge function alone (values), perimeters by summing chord lengths of the
section curve with Richardson-free spectral differentiation: periodic trapezoid in an angle adapted to the stretched ellipse; random planes."""
import numpy as np, sys
def cheb(co,x):               # Clenshaw
    b1=b2=0*x
    for c in co[:0:-1]: b1,b2=2*x*b1-b2+c,b1
    return x*b1-b2+co[0]
def gaugeval(d,sign,w):       # gauge in A^{-1}-coordinates at unit vectors w (3,N): written from the formulas in the report
    a,beta,th,amp=d['par']; n,J,b=int(d['n']),int(d['J']),float(d['b']); t2=w[2]**2; r2=w[0]**2+w[1]**2; om=np.arctan2(np.abs(w[2]),np.sqrt(r2))
    c4=((w[0]+1j*w[1])**4).real               # r^4 cos 4phi
    x=(np.arcsinh(b*np.sqrt(t2))**2-np.arcsinh(b*np.sqrt(r2))**2)/np.arcsinh(b)**2
    p=1-th*om**4*np.exp(-(om/beta)**2)+amp*np.exp(-t2/.04)*c4*1.0/np.maximum(1,1)
    zz=(w[0]+1j*w[1])**4; co=d['co'].reshape(J,n)
    for j in range(J): p=p+sign*(zz**j).real*cheb(co[j],x)
    return p
def perim(d,sign,nu,N):       # nu: normal of the plane of the ACTUAL body A K; points A w/p(w)
    a=d['par'][0]; m=nu*np.array([1,1,a]); m/=np.linalg.norm(m)          # A(m^perp)=nu^perp iff m ~ A nu
    e1=np.array([-m[1],m[0],0]); e1/=np.linalg.norm(e1); e2=np.cross(m,e1)
    g=np.arange(N)*2*np.pi/N; k=np.sqrt(1+(a*a-1)*e2[2]**2)                # angle in the stretched plane
    k=np.sqrt(k); W=np.outer(e1,k*np.cos(g))+np.outer(e2,np.sin(g)); W/=np.linalg.norm(W,axis=0)
    X=W/gaugeval(d,sign,W); X[2]*=a
    fr=np.fft.fftfreq(N,1/N); dX=np.fft.ifft(1j*fr*np.fft.fft(X,axis=1),axis=1).real
    assert np.abs(nu@X).max()<1e-10*a
    return np.linalg.norm(dX,axis=0).sum()*2*np.pi/N
def curvmin(d,sign,M=20000,h=2e-4,seed=3):   # min over random (w,tangent) of p+p'' along great circles / convexity
    rng=np.random.default_rng(seed); w=rng.normal(size=(3,M)); w[2]*=rng.choice([.05,.3,1],M); w/=np.linalg.norm(w,axis=0)
    v=rng.normal(size=(3,M)); v-=w*(v*w).sum(0); v/=np.linalg.norm(v,axis=0); f=lambda s:gaugeval(d,sign,np.cos(s)*w+np.sin(s)*v)
    return (f(0)+(-f(2*h)+16*f(h)-30*f(0)+16*f(-h)-f(-2*h))/(12*h*h)).min()
def report(fn,K=300,N=4096):
    d=np.load(fn); rng=np.random.default_rng(1); a=d['par'][0]; out=[]
    for i in range(K):
        nu=rng.normal(size=3); nu[2]*=rng.choice([1,.1,.01,10]); nu/=np.linalg.norm(nu)
        P,M=perim(d,1,nu,N),perim(d,-1,nu,N); out.append((P,M))
    out=np.array(out); w=rng.normal(size=(3,20000)); w[2]*=.2; w/=np.linalg.norm(w,axis=0); gp,gm=gaugeval(d,1,w),gaugeval(d,-1,w)
    u,wu=np.polynomial.legendre.leggauss(400); ph=(np.arange(64)+.5)*2*np.pi/64; U,PH=np.meshgrid(u,ph,indexing='ij'); WW=np.array([np.sqrt(1-U**2)*np.cos(PH),np.sqrt(1-U**2)*np.sin(PH),U]).reshape(3,-1)
    vol=[a*(gaugeval(d,s,WW).reshape(U.shape)**-3*wu[:,None]).sum()*2*np.pi/64/3 for s in(1,-1)]
    return dict(maxdiff=np.abs(gp-gm).max(),maxdL=np.abs(out[:,0]-out[:,1]).max(),maxrel=np.abs(out[:,0]/out[:,1]-1).max(),Lrange=(out.min(),out.max()),vol=vol,minconv=(curvmin(d,1),curvmin(d,-1)))
if __name__=='__main__':
    for f in sys.argv[1:]: print(f,report(f),flush=True)
