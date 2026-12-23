"""Own check of Proposition 1.  Generic non-symmetric chord-parametrised meridian gamma*+eta*(...), true T by quadrature,
symbols by 2D FFT of b.  Prints k^2 * (weighted column norm of R) and its scaling in eta; also control runs with kappa:=r and
with q^:=0, which must grow with k."""
import numpy as np
from math import gamma,pi
from ref_section import Zall,leg
L=3
def run(n,eta,ls,h=None,control=None,rho=.02):
    lam=(n-2)/2; h=np.sqrt(3/(n+2)) if h is None else h; a=np.arccos(h); s=np.sin(a)
    f=lambda u:.6*np.cos(3*u)+.5*np.cos(2*u)+.3*np.cos(5*u)-.4*np.cos(u)+.2
    w=lambda u:.4*np.sin(u)-.3*np.sin(2*u)+.2*np.sin(4*u)
    df=lambda u:-1.8*np.sin(3*u)-np.sin(2*u)-1.5*np.sin(5*u)+.4*np.sin(u)
    dw=lambda u:.4*np.cos(u)-.6*np.cos(2*u)+.8*np.cos(4*u)
    X=lambda u:np.cos(u)*(1+eta*f(u))-eta*w(u)*np.sin(u); Y=lambda u:np.sin(u)*(1+eta*f(u))+eta*w(u)*np.cos(u)
    dX=lambda u:-np.sin(u)*(1+eta*(f(u)+dw(u)))+eta*(df(u)-w(u))*np.cos(u)
    dY=lambda u: np.cos(u)*(1+eta*(f(u)+dw(u)))+eta*(df(u)-w(u))*np.sin(u)
    def b(x,u):
        ex=X(x+a)-X(x-a); ey=Y(x+a)-Y(x-a); l=np.hypot(ex,ey); n1=ey/l; n2=-ex/l; q=n1*X(x+a)+n2*Y(x+a)
        e=lambda v:(n1*X(v)+n2*Y(v)-q)/(np.cos(v-x)-np.cos(a))
        return (np.sin(x)/n2)**(n-3)*np.hypot(dX(u),dY(u))*(Y(u)/np.sin(u))*(e(u)*e(-u))**((n-4)/2)
    # symbols
    N=128; g=2*pi*(np.arange(N)+.5)/N; xx,uu=np.meshgrid(g,g+2*pi*.13/N*0,indexing='ij')
    B=np.fft.fft2(b(xx,uu))/N**2; m=np.fft.fftfreq(N,1/N).round().astype(int)
    B*=np.exp(-1j*pi/N*(m[:,None]+m[None,:]))
    x=2*pi*np.arange(N)/N; Em=np.exp(1j*np.outer(x,m))
    bp=((Em@B)*np.exp(1j*np.outer(x+a,m))).sum(1).real; bm=((Em@B)*np.exp(1j*np.outer(x-a,m))).sum(1).real
    dp=((Em@(1j*m[:,None]*B))*np.exp(1j*np.outer(x+a,m))).sum(1).real; dm=((Em@(1j*m[:,None]*B))*np.exp(1j*np.outer(x-a,m))).sum(1).real
    lp,lm=dp/bp,dm/bm
    r=.5*lam*(lam-1)/np.tan(a); kap=r-lam*lp.mean()
    kk=r if control=='kappa' else kap
    F=lambda y:np.fft.fft(y)/N; ev=lambda c,x0:(np.exp(1j*np.outer(x+x0,m))@c).real
    def inv(y):
        c=F(y); c[0]=0; c[N//2]=0; mm=m.copy(); mm[0]=1; return np.where((m==0)|(abs(m)>40),0,c/(2j*np.sin(mm*a)))
    lv=inv(np.log(bm)-np.log(bp)); v=np.exp(ev(lv,0)); e1=bp*np.exp(ev(lv,a))
    qh=inv(2*(kap-r)+lam*(lp-lm)); 
    if control=='q': qh=0*qh
    q0=ev(qh,0); sig=ev(qh,a)+r-kap-lam*lp
    v0,v1,E0,E1=F(v),1j*F(v*q0),F(e1),1j*F(e1*sig)
    band=30; out=[]
    c=gamma(2*lam)/gamma(lam)*(2*s)**(-lam)
    LM=max(ls)+2*band+10
    t,wt=leg(LM+40); xg=np.arccos(t); wt=wt*(1-t*t)**(lam-.5)
    NA=2*LM+200; al=pi*(np.arange(NA)+.5)/NA; wa=np.sin(al)**(n-3); wa/=wa.sum()
    W=np.empty((len(t),NA)); U=np.empty((len(t),NA))
    for i,x0 in enumerate(xg):
        c1=h*np.cos(x0)-s*np.sin(x0)*np.cos(al); U[i]=c1; W[i]=b(x0,np.arccos(c1))*wa
    Zg=Zall(LM,t,n); nrm=(Zg**2)@wt
    Zh=Zall(LM,np.array(h),n)
    for l in ls:
        k=l+lam; j=np.arange(max(0,l-band),l+band+1); d=j-l
        coef=(j+lam)**lam*(v0[d]+v1[d]/k)
        psi=np.zeros(U.shape,complex); Zm=np.ones_like(U); Zc=U.copy()
        for i in range(0,j[-1]+1):
            if i>=j[0]: psi+=coef[i-j[0]]*Zm
            i1=i+1; Zm,Zc=Zc,(2*(i1+lam)*U*Zc-i1*Zm)/(i1+2*lam)
        Tp=(psi*W).sum(1)
        cf=(Zg@(wt*Tp))/nrm
        dk=k**lam*Zh[l]/c-2*(kk-r)*np.sin(k*a-pi*lam/2)/k
        ed=np.zeros(LM+1,complex); ed[j]=dk*(E0[d]+E1[d]/k)
        R=(cf/c-ed)[:l+band]; J=np.arange(len(R))
        out.append(k*k*np.sum(abs(R)*np.exp(rho*abs(J-l))))
    return kap-r,np.array(out)
np.set_printoptions(precision=4,suppress=True,linewidth=140)
ls=[5,10,20,40,80,160,320]
for n in (3,5):
    for eta in (.02,.01,.005):
        dk,o=run(n,eta,ls); print('n',n,'eta',eta,'kappa-r',round(dk,6),'k^2|R|/eta at l=',ls,o/eta)
    print('   control kappa:=r ',run(n,.01,ls,control='kappa')[1]/.01); print('   control q^:=0    ',run(n,.01,ls,control='q')[1]/.01)
