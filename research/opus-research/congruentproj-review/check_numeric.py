"""Independent numerical tests for the referee report (floating point, exploration only).
Own conventions: functions on S^2 are given by callables; frames are parallel-transported by explicit rotation,
derivatives are central differences.  No code shared with verify_identities.py."""
import numpy as np
from scipy.optimize import least_squares
rng=np.random.default_rng(1)
T=2*np.pi*np.arange(64)/64
def rot(axis,s):
    a=axis/np.linalg.norm(axis);K=np.array([[0,-a[2],a[1]],[a[2],0,-a[0]],[-a[1],a[0],0]])
    return np.eye(3)+np.sin(s)*K+(1-np.cos(s))*K@K
def frame():
    q,_=np.linalg.qr(rng.normal(size=(3,3)));return q if np.linalg.det(q)>0 else q@np.diag([1,1,-1])
def modes(f,Q,m):            # Q columns e1,e2,u
    v=np.outer(np.cos(T),Q[:,0])+np.outer(np.sin(T),Q[:,1]);return np.mean(f(v)*np.exp(-1j*m*T))
def D(h,Q,sgn,s=1e-4):       # move u towards e1 (rotate about e2) and towards e2 (rotate about -e1)
    d1=(h(rot(Q[:,1],s)@Q)-h(rot(Q[:,1],-s)@Q))/(2*s); d2=(h(rot(-Q[:,0],s)@Q)-h(rot(-Q[:,0],-s)@Q))/(2*s)
    return d1+sgn*1j*d2
# --- A: Lemma 1 and commutator on random polynomials of degree 7
exps=[(a,b,c) for a in range(8) for b in range(8-a) for c in range(8-a-b)]
co=rng.normal(size=len(exps)); f=lambda v:sum(c*v[:,0]**e[0]*v[:,1]**e[1]*v[:,2]**e[2] for c,e in zip(co,exps))
w1=w2=w3=0
for _ in range(20):
    Q=frame()
    for m in range(-3,8):
        F=lambda k:(lambda q:modes(f,q,k))
        w1=max(w1,abs(D(F(m),Q,1)-D(F(m-2),Q,-1)))
        c=D(lambda q:D(F(m),q,1),Q,-1)-D(lambda q:D(F(m),q,-1),Q,1); w2=max(w2,abs(c+2*m*F(m)(Q)))
        a=.7; Qr=Q.copy();Qr[:,0]=np.cos(a)*Q[:,0]+np.sin(a)*Q[:,1];Qr[:,1]=-np.sin(a)*Q[:,0]+np.cos(a)*Q[:,1]
        w3=max(w3,abs(F(m)(Qr)-np.exp(1j*m*a)*F(m)(Q)))
print("A. Lemma 1 err %.1e  commutator err %.1e  weight err %.1e"%(w1,w2,w3))
# --- B: recursion (7) purely algebraically: random first/second jets of alpha, random H; D_-D_+ - D_+D_- computed from (5),(6) by
#        differentiating along random curves is equivalent to the product rule below (rederived by hand by the referee).
def Bcheck():
    al=rng.uniform(.2,2.9); a1,a2,a11,a12,a22=rng.normal(size=5); s,c=np.sin(al),np.cos(al)
    p=a1+1j*a2; q=a1-1j*a2; pp=a11-a22+2j*a12; mm=a11-a22-2j*a12; L=a11+a22   # D+D+a, D-D-a, Lap a
    tp,tm,sp,sm=p/s,q/s,p*c/s,q*c/s
    dp=lambda x,xx:xx/s-c/s**2*x*p; dm=lambda x,xx:xx/s-c/s**2*x*q
    Dptp,Dmtm=dp(p,pp),dm(q,mm); Lsig=c/s*L-(a1**2+a2**2)/s**2
    Ep,Em,B=Dptp-sp*tp,Dmtm-sm*tm,(tp*tm).real-Lsig+2
    e=0
    for m in(5,7,9,11):
        H={k:rng.normal()+1j*rng.normal() for k in(m-2,m,m+2)}
        DpH=lambda k:.5*((k-2)*tm*H[k-2]-k*sp*H[k]); DmH=lambda k:.5*(k*sm*H[k]-(k+2)*tp*H[k+2])
        DmDp=.5*((m-2)*(Dmtm*H[m-2]+tm*DmH(m-2))-m*(Lsig*H[m]+sp*DmH(m)))
        DpDm=.5*(m*(Lsig*H[m]+sm*DpH(m))-(m+2)*(Dptp*H[m+2]+tp*DpH(m+2)))
        e=max(e,abs(DmDp-DpDm+2*m*H[m]-.5*(Em*(m-2)*H[m-2]+2*B*m*H[m]+Ep*(m+2)*H[m+2])))
    # y=cot a formulas
    y=c/s; y1,y2=-a1/s**2,-a2/s**2; sec=lambda aa,x,z:-aa/s**2+2*c/s**3*x*z
    y11,y12,y22=sec(a11,a1,a1),sec(a12,a1,a2),sec(a22,a2,a2)
    e2=abs(Ep+s*(y11-y22+2j*y12)); e3=abs(B-(2*s**4*(y1**2+y2**2)+s**2*y*(y11+y22)+2)); return e,e2,e3
print("B. recursion / E_+ / B errs",np.max([Bcheck() for _ in range(300)],axis=0))
# --- C: search for counterexamples.  odd f fixed; unknown odd g and angles at all normals (translation removed: modes m=3,5,7,..)
odd=[e for e in exps if sum(e) in(3,5,7)]
def basis(degs,seed):   # polynomials of exact degree d in degs; restricted to S^2; includes lower ones through |x|^2
    return [e for e in exps if sum(e) in degs]
N=[frame() for _ in range(150)]
def table(E,ms): return np.array([[[modes(lambda v:v[:,0]**e[0]*v[:,1]**e[1]*v[:,2]**e[2],Q,m) for e in E] for m in ms] for Q in N])
def search(degs,ms,starts,special=None):
    E=basis(degs,0); A=table(E,ms); out=[]
    G=A.transpose(0,1,2).reshape(-1,len(E)); G=np.vstack([G.real,G.imag])
    U_,S_,Vt=np.linalg.svd(G,full_matrices=False); r=(S_>1e-9*S_[0]).sum(); V=Vt[:r].T/S_[:r]     # orthonormal coordinates modulo linear forms
    M=np.einsum('qme,er->qmr',A,V); ms=np.array(ms)
    for st in range(starts):
        cf=rng.normal(size=r) if special is None else np.linalg.lstsq(V,np.array([special.get(e,0.) for e in E]),rcond=None)[0]
        cf/=np.linalg.norm(cf); F=M@cf
        al0=rng.uniform(0,2*np.pi,len(N)); g0=rng.normal(size=r); g0/=np.linalg.norm(g0)
        def res(x):
            z=np.exp(1j*np.outer(x[r:],ms))*F-M@x[:r]; return np.concatenate([z.real.ravel(),z.imag.ravel()])
        def jac(x):
            z=1j*ms*np.exp(1j*np.outer(x[r:],ms))*F; J=np.zeros((2*z.size,len(x)));k=len(ms)
            Mr=-M.reshape(-1,r); J[:z.size,:r]=Mr.real;J[z.size:,:r]=Mr.imag
            for i in range(len(N)): J[i*k:(i+1)*k,r+i]=z[i].real;J[z.size+i*k:z.size+(i+1)*k,r+i]=z[i].imag
            return J
        s=least_squares(res,np.concatenate([g0,al0]),jac=jac,max_nfev=400); g=s.x[:r]
        out.append((np.sqrt(2*s.cost),min(np.linalg.norm(g-cf),np.linalg.norm(g+cf))))
    return r,out
for name,degs,ms,n,sp in[("cubic f",(3,),(3,),25,None),("f=xyz (3-fold everywhere)",(3,),(3,),15,{(1,1,1):1.}),("f=z^3",(3,),(3,),15,{(0,0,3):1.})]:
    r,o=search(degs,ms,n,sp); z=[x for x in o if x[0]<1e-6]
    print("C. %-28s dim %2d: %d/%d starts reach residual 0; max dist of those g to {f,-f}: %.1e"
          %(name,r,len(z),len(o),max([x[1] for x in z],default=0)))
# --- D: weaker necessary condition |G_m|=|F_m| for all m>=3 at 150 normals, unknown g only (no angles): any counterexample would show up here
def searchD(deg,ms,targets,starts):
    E=basis((deg,),0); A=table(E,ms); G=A.reshape(-1,len(E)); G=np.vstack([G.real,G.imag])
    _,S_,Vt=np.linalg.svd(G,full_matrices=False); r=(S_>1e-9*S_[0]).sum(); V=Vt[:r].T/S_[:r]
    M=(A@V).reshape(-1,r); hit=tot=0; far=0.
    for k in range(targets):
        cf=rng.normal(size=r); cf/=np.linalg.norm(cf); F2=abs(M@cf)**2
        for _ in range(starts):
            g=rng.normal(size=r); g/=np.linalg.norm(g)
            s=least_squares(lambda x:abs(M@x)**2-F2,g,jac=lambda x:2*(np.conj(M@x)[:,None]*M).real,xtol=1e-14,ftol=1e-14,gtol=1e-14,max_nfev=500); tot+=1
            if np.sqrt(2*s.cost)<1e-9: hit+=1; far=max(far,min(np.linalg.norm(s.x-cf),np.linalg.norm(s.x+cf)))
    return r,hit,tot,far
for deg,ms in((3,(3,)),(5,(3,5)),(7,(3,5,7))):
    print("D. degree<=%d: dim %d, %d/%d starts reach residual 0; max dist of those g to {f,-f}: %.1e"%((deg,)+searchD(deg,ms,8,15)))
