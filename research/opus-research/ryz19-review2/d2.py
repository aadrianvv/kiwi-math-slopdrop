# solve the full proof system F(z)=(V,H,k,alpha)=0 (n=3) with frozen kappa=r+eps*b0; then divisors and remainder at the solution
from p1 import *
import p1
n=int(sys.argv[1]) if len(sys.argv)>1 else 3
h=np.sqrt(3/(n+2)); P=setup(n,h,330); lam,a=P['lam'],P['a']; M=26; I,J=8,10
def Zl(l,s):
    z0,z1=np.ones_like(s),s
    if l==0: return z0
    for i in range(1,l): z0,z1=z1,(2*(i+lam)*s*z1-i*z0)/(i+2*lam)
    return z1
# Z-coefficients of cos(qu): columns A_q[:,0]
Qm=46; A=[np.eye(60),P['G'][:60,:60]]
for p in range(1,Qm): A.append(2*A[1]@A[-1]-A[-2])
CZ=np.array([A[q][:,0] for q in range(Qm)])        # cos(qu)=sum_l CZ[q,l] Z_l
ZX=np.array([Zl(l,np.cos(x)) for l in range(60)]).T
Ch=(CZ*P['Z'][:60])@ZX.T                            # Ch[q,x] = C_h cos(qu) at x
w2=np.array([1]+[2]*(Qm-1)); CX=np.cos(np.outer(np.arange(Qm),x))
def merid(z):   # gamma=gamma*+psi N*+w gamma*' ; psi cos modes 0..M, w sin modes 1..M
    f=z[:M+1]; w=np.r_[0,z[M+1:2*M+1]]; gx=np.zeros(M+2); gy=np.zeros(M+2); gx[1]=gy[1]=1
    for i in range(M+1):
        gx[i+1]+=f[i]/2; gx[abs(i-1)]+=f[i]/2; gy[i+1]+=f[i]/2
        if i==0: gy[1]+=f[0]/2
        else: gy[i-1]-=f[i]/2
        if i: gx[i-1]-=w[i]/2; gx[i+1]+=w[i]/2; gy[i+1]+=w[i]/2; gy[i-1]+=w[i]/2
    gy[0]=0
    return gx,gy
def system(z,eps,b0):
    gx,gy=merid(z); c,s1,s2=z[2*M+1:]
    o=objects(gx,gy,P); mx=np.arange(M+2)
    X=np.cos(np.outer(x,mx))@gx; Y=np.sin(np.outer(x,mx))@gy; X1=-np.sin(np.outer(x,mx))@(mx*gx); Y1=np.cos(np.outer(x,mx))@(mx*gy)
    S=np.hypot(X1,Y1); N1,N2=Y1/S,-X1/S; q,n1=o['q'][:,None],o['n1'][:,None]
    g=(X*N1+Y*N2)[None,:]-q*(n1*N1[None,:]+(N2/Y)[None,:]*(q-n1*X[None,:]))
    cg=two(g*o['b'])[:Qm,:Qm].real*w2[:,None]*w2[None,:]
    Acal=((cg@Ch)*CX).sum(0)/(n-1)
    V=Acal-c-s1*Zl(I,o['n1'])-s2*Zl(J,o['n1']); H=o['q']-h
    cs=lambda f: np.r_[F(f)[0].real,2*F(f)[1:M+1].real]
    kap=reduction(o,P)[0]
    f=F(X*np.cos(x)+Y*np.sin(x)); f=np.r_[f[0].real,2*f[1:Qm].real]; al=(f@CZ[:,3])-eps
    return np.r_[cs(V),cs(H),kap-P['r']-eps*b0,al],Acal
def seed(b0):
    zc=lambda l: np.array([1]+[2]*M)*np.array([F(Zl(l,np.cos(x)))[q].real for q in range(M+1)])
    a8,a10=zc(I),zc(J); q=np.arange(M+1); Dk=lambda f:-lam*(n-4)/4/np.tan(a)*(q@f)
    y1,y2=np.linalg.solve([[a8[0],a10[0]],[Dk(a8),Dk(a10)]],[0,b0])
    f=zc(3)+y1*a8+y2*a10; w=f[1:]/np.tan(a)/np.tan(q[1:]*a)
    return np.r_[f,w,0,y1*P['Z'][I],y2*P['Z'][J]]
def newton(eps,b0):
    z=np.zeros(2*M+4); z[2*M+1]=(1-h*h)/(n-1); z[:2*M+4]+=eps*seed(b0)
    hist=[]
    from numpy import linalg
    for it in range(9):
        f,_=system(z,eps,b0); hist.append(abs(f).max())
        if hist[-1]<3e-14 or (it>6): break
        Jm=np.array([(system(z+d,eps,b0)[0]-system(z-d,eps,b0)[0])/2e-5 for d in 1e-5*np.eye(len(z))]).T
        z=z-np.linalg.solve(Jm,f)
    return z,hist
if __name__=="__main__":
    for eps in (.01,.005):
        for b0 in (0,.5,1.):
            z,hist=newton(eps,b0); gx,gy=merid(z)
            kap,D,R,Rt=Rem(gx,gy,P); k=P['k']; use=np.arange(300)!=3
            rat=k[:300]**2*abs(D[:300])/eps; col=abs(Rt)[:300,:300].sum(0)*k[:300]**2/eps
            o=np.argsort(np.where(use,rat,9e99))[:4]
            print("n",n,"eps",eps,"b0",b0,"Newton","/".join("%.0e"%t for t in hist),"c-c*,s1,s2 %.2e %.2e %.2e"%(z[-3]-(1-h*h)/(n-1),z[-2],z[-1]),"tail psi %.0e w %.0e"%(abs(z[M-3:M+1]).max(),abs(z[2*M-3:2*M+1]).max()),
              "| (kap-r)/eps %.4f"%((kap-P['r'])/eps),"min k^2|d_k|/eps:",["l=%d: %.2f"%(i,rat[i]) for i in o],"d_L/eps %.3f"%(D[3]/eps),"C0~max col %.2f"%col.max(),"| max_k!=L |Rt col|/|d_k| %.3f"%(np.max(col[use]/rat[use])),flush=True)
