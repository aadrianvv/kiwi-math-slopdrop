"""Stand-alone floating-point check (evidence, not a proof) of the numerical pair in pair.txt, n=4.
K_pm = {x in R^4 : N_pm(D x) <= 1}, D=diag(1,1,1,1/a), N_pm(v)=|v|(q(t) +- f(s,t)), s=v3/|v|, t=v4/|v|,
q even polynomial with q+q'' (in latitude) = const*(m0+t^28), q(0)=1;  f = sum c * H_m(s,t) C_j(t) (m even, degree m+j even).
The mean width of K cap nu^perp is computed FROM THE DEFINITION: support function h(u)=max u.x/N(x) by maximisation, averaged over
unit vectors u in nu^perp.  No linearisation and no curvature formula is used.   python verify_pair.py [planes] [nodes]"""
import numpy as np, os, sys
from scipy.special import eval_gegenbauer, eval_legendre, gammaln
here=os.path.dirname(os.path.abspath(__file__)); F=open(os.path.join(here,"pair.txt")); a,m0=map(float,F.readline().split()[1:3]); rows=np.loadtxt(F)
if len(sys.argv)>3: a+=float(sys.argv[3])          # optional shift of a, for comparison
K=14; A=[0.]*(K+2)
for k in range(K,-1,-1): A[k]=((1. if k==K else m0 if k==0 else 0.)-(2*k+2)*(2*k+1)*A[k+1])/(1-4*k*k)
A=np.array(A[:K+1])/A[0]
def gauge(x):  # x (...,4) -> N_+, N_-
    v=x/np.array([1,1,1,a]); r=np.sqrt((v**2).sum(-1)); s=v[...,2]/r; t=v[...,3]/r; R=np.sqrt(np.maximum(1-t*t,1e-300)); f=0
    for m in np.unique(rows[:,0]).astype(int):
        P=R**m*eval_legendre(m,np.clip(s/R,-1,1)); g=0
        for _,j,c in rows[rows[:,0]==m]:
            j=int(j); l=m+1; ln=np.log(np.pi)+(1-2*l)*np.log(2)+gammaln(j+2*l)-gammaln(j+1)-np.log(j+l)-2*gammaln(l)
            g=g+c*np.exp(-ln/2)*eval_gegenbauer(j,l,t)
        f=f+P*g
    q=np.polyval(A[::-1],t*t); return r*(q+f),r*(q-f),np.abs(f).max()
def meanwidth(nu,nz,nph):
    n=nu/np.linalg.norm(nu); b2=np.eye(4)[3]-n*n[3]; b2/=np.linalg.norm(b2); B=np.linalg.svd(np.array([n,b2]))[2]; E=np.array([B[2],B[3],b2])
    x,w=np.polynomial.legendre.leggauss(nz); x=(x+1)/2;w=w/2; k=4.; c=np.sinh(k*x)/np.sinh(k); w=w*k*np.cosh(k*x)/np.sinh(k)  # cluster near the equator
    ph=(np.arange(nph)+.5)*2*np.pi/nph; C,P=np.meshgrid(c,ph,indexing='ij'); W=np.repeat(w,nph)/nph; C=C.ravel();P=P.ravel();S=np.sqrt(1-C*C)
    u=np.array([S*np.cos(P),S*np.sin(P),C]).T; out=[]; fm=0
    for sg in (0,1):
        N=lambda y:gauge(y@E)[sg]
        # maximise u.y/N(y): Newton on the angles (al,be) of y=(cos al cos be, cos al sin be, sin al), start by a coarse search in al
        al=np.linspace(0,np.pi/2,60)[:-1]; Y=lambda al,be:np.stack([np.cos(al)*np.cos(be),np.cos(al)*np.sin(be),np.sin(al)],-1)
        L=lambda al,be:np.log((u*Y(al,be)).sum(-1))-np.log(N(Y(al,be)))
        val=np.array([L(np.full(len(u),z),P) for z in al]); z=al[val.argmax(0)]; b=P.copy(); h=2e-4; best=val.max(0)
        for it in range(30):
            f0=L(z,b);fp,fm_,gp,gm=L(z+h,b),L(z-h,b),L(z,b+h),L(z,b-h);xy=(L(z+h,b+h)-L(z+h,b-h)-L(z-h,b+h)+L(z-h,b-h))/4/h/h
            g1,g2=(fp-fm_)/2/h,(gp-gm)/2/h;H1,H2=(fp-2*f0+fm_)/h/h,(gp-2*f0+gm)/h/h; d=H1*H2-xy*xy; bad=(d<=0)|(H1>=0); d=np.where(bad,1,d)
            dz=np.where(bad,.02*np.sign(g1),-(H2*g1-xy*g2)/d);db=np.where(bad,0,-(H1*g2-xy*g1)/d); lam=np.minimum(1,.05/np.maximum(np.hypot(dz,db),1e-300)); 
            zn,bn=z+lam*dz,b+lam*db; worse=L(zn,bn)<f0-1e-14; zn=np.where(worse,z+.2*lam*dz,zn);bn=np.where(worse,b+.2*lam*db,bn); st=max(abs(zn-z).max(),abs(bn-b).max()); z,b=zn,bn
            if st<1e-7: break
        out.append(2*(W@np.exp(L(z,b)))); 
    return out[0],out[1],st
if __name__=="__main__":
    npl=int(sys.argv[1]) if len(sys.argv)>1 else 20; nz=int(sys.argv[2]) if len(sys.argv)>2 else 60; rng=np.random.default_rng(5); D=[]
    x=rng.normal(size=(20000,4))*np.array([1,1,1,a]); print("max|f|=%.2e (gauges q+-f)"%gauge(x)[2])
    for i in range(npl):
        nu=rng.normal(size=4)*np.array([1,1,1,rng.choice([.1,.5,1,4])]); p,m,st=meanwidth(nu,nz,24); q=meanwidth(nu,int(nz*1.5),36) if i<2 else None
        D.append(abs(p-m)/p); print("nu_4/|nu|=%.3f  w+=%.14f w-=%.14f rel.diff %.1e"%(nu[3]/np.linalg.norm(nu),p,m,D[-1]),"(last step %.0e)"%st,"refined rule: %.14f %.1e"%(q[0],abs(q[0]-q[1])/q[0]) if q else "",flush=True)
    print("max relative difference of mean widths over %d random hyperplanes: %.2e"%(npl,max(D)))
