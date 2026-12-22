"""Independent tests, part 2: half-strip 0<s<L, u=0 at s=0 and at theta=0,pi (a half-disc domain), data at s=L.
Mercator variable xi=log tan(theta/2) resolves both boundary layers (theta ~ e^{-xi_max}). Second-order FD + damped Newton.
Floating point, exploratory."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, sys
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
c,s_=np.cos,np.sin
def setup(A0,pert,L,ns,nx,xm):
    s=np.linspace(0,L,ns+1); xi=np.linspace(-xm,xm,nx+1); th=2*np.arctan(np.exp(xi))
    S,TH=np.meshgrid(s,th,indexing='ij'); r=np.exp(-S); x,y=r*c(TH),r*s_(TH)
    P=pert(x,y); a11,a12,a22=A0[0,0]+P[0],A0[0,1]+P[1],A0[1,1]+P[2]
    C,Z=c(TH),s_(TH)
    Qss=a11*C*C+2*a12*C*Z+a22*Z*Z; Qtt=a11*Z*Z-2*a12*C*Z+a22*C*C; Qst=a11*C*Z-a12*(C*C-Z*Z)-a22*C*Z
    return dict(s=s,xi=xi,th=th,S=S,TH=TH,Q=(Qss,Qst,Qtt),mu=0,ds=s[1]-s[0],dx=xi[1]-xi[0],ch=np.cosh(xi),sh=np.sinh(xi))
def solve(G,far,u0=None,verbose=False):
    ns,nx=len(G['s'])-1,len(G['xi'])-1; n1,n2=ns-1,nx-1; ds,dx=G['ds'],G['dx']
    I1,I2=sp.identity(n1),sp.identity(n2); D=lambda n,h:sp.diags([-1.,1.],[-1,1],shape=(n,n))/(2*h); DD=lambda n,h:sp.diags([1.,-2.,1.],[-1,0,1],shape=(n,n))/h**2
    # equation divided by cosh^2 xi:  sech^2 (u_ss+Qss us^2)+2 Qst sech us ux + u_xx + tanh u_x + Qtt ux^2 = 0
    se=np.tile(1/G['ch'][1:-1],n1); ta=np.tile(np.tanh(G['xi'][1:-1]),n1)
    Ds,Dx=sp.kron(D(n1,ds),I2).tocsr(),sp.kron(I1,D(n2,dx)).tocsr(); Dss,Dxx=sp.kron(DD(n1,ds),I2),sp.kron(I1,DD(n2,dx))
    Lin=(sp.diags(se**2)@Dss+Dxx+sp.diags(ta)@Dx).tocsr(); q=[a[1:-1,1:-1].ravel() for a in G['Q']]
    B=np.zeros((n1,n2)); B[-1]=far[1:-1]; bs=(B/(2*ds)).ravel(); bl=(B/ds**2).ravel()*se**2
    def F(u):
        us,ux=Ds@u+bs,Dx@u; return Lin@u+bl+q[0]*(se*us)**2+2*q[1]*se*us*ux+q[2]*ux**2,us,ux
    u=(u0[1:-1,1:-1].ravel() if u0 is not None else np.zeros(n1*n2)); f,us,ux=F(u); nf=abs(f).max()
    for it in range(25):
        J=Lin+sp.diags(2*q[0]*se**2*us+2*q[1]*se*ux)@Ds+sp.diags(2*q[1]*se*us+2*q[2]*ux)@Dx
        d=sl.spsolve(J.tocsc(),-f); t=1.
        while True:
            f2,us2,ux2=F(u+t*d); n2f=np.linalg.norm(f2)
            if n2f<np.linalg.norm(f)*(1-1e-4*t) or t<1e-6: break
            t/=2
        u=u+t*d; f,us,ux=f2,us2,ux2; nf=abs(f).max()
        if nf<1e-10 or abs(d).max()<1e-11: break
    U=np.zeros((ns+1,nx+1)); U[-1]=far; U[1:-1,1:-1]=u.reshape(n1,n2); 
    if verbose: print("   newton its",it+1,"res %.1e"%nf)
    if nf>1e-7: raise RuntimeError("Newton did not converge, res %.1e"%nf)
    return U
def profile(A0,th):
    ev=np.linalg.eigvalsh(A0); k=brentq(lambda k:(1+k*ev[0])*(1+k*ev[1])-4,1e-9,100)
    F0=lambda w:A0[0,0]*c(w)**2+2*A0[0,1]*c(w)*s_(w)+A0[1,1]*s_(w)**2
    sol=solve_ivp(lambda t,y:[1+k*F0(y[0]),0],(0,np.pi),[-np.pi/2,0],rtol=1e-11,atol=1e-12,dense_output=True)
    g=lambda t,p:[k*np.tan(t-sol.sol(t)[0])]
    m=len(th)//2; a=solve_ivp(g,(np.pi/2,th[-2]),[0],t_eval=th[m+1:-1],rtol=1e-10,atol=1e-11).y[0]; b=solve_ivp(g,(np.pi/2,th[1]),[0],t_eval=th[1:m][::-1],rtol=1e-10,atol=1e-11).y[0][::-1]
    return k,np.concatenate([[np.nan],b,[0],a,[np.nan]])
if __name__=="__main__":
    np.set_printoptions(precision=4,suppress=True,linewidth=160)
    zero=lambda x,y:(0*x,0*x,0*x); var=lambda x,y:(.8*x+.5*y,.3*y-.2*x,1.0*y-.6*x)
    R=lambda w:np.array([[c(w),-s_(w)],[s_(w),c(w)]])
    L=9.; ns,nx=144,204; xm=17.; which=sys.argv[1]
    print("== 0. calibration, isotropic c=1.3, exact u=log(1+a(e^s-e^-s) sin t)/1.3 on the half-disc")
    for (n,m) in (((ns//2,nx//2),(ns,nx)) if which=="0" else ()):
        G=setup(1.3*np.eye(2),zero,L,n,m,xm); ex=np.log1p(.7*(np.exp(G['S'])-np.exp(-G['S']))*s_(G['TH']))/1.3; ex[:,0]=ex[:,-1]=0
        print("  grid",(n,m),"max error %.2e"%abs(solve(G,ex[-1],verbose=True)-ex).max())
    for name,A0,pert in (("1. A0=diag(.6,2.4), tangent along eigenvector, const",np.diag([.6,2.4]),zero),("2. same eigenvalues, rotated 40deg, variable A",R(.7)@np.diag([.6,2.4])@R(.7).T,var)):
        if which!=name[0]: continue
        print("==",name); G=setup(A0,pert,L,ns,nx,xm); mid=nx//2; th=G['th']; i=lambda x:int(round(x/G['ds']))
        k,ph=profile(A0,th); M=(th>.15)&(th<np.pi-.15); inn=slice(1,-1)
        Qmax=max(np.linalg.eigvalsh(np.array([[G['Q'][0].ravel()[j],G['Q'][1].ravel()[j]],[G['Q'][1].ravel()[j],G['Q'][2].ravel()[j]]]))[1] for j in range(0,G['S'].size,37))
        Qmin=min(np.linalg.eigvalsh(np.array([[G['Q'][0].ravel()[j],G['Q'][1].ravel()[j]],[G['Q'][1].ravel()[j],G['Q'][2].ravel()[j]]]))[0] for j in range(0,G['S'].size,37))
        E=np.exp(L)*s_(th); E[[0,-1]]=0
        fam={"A: log(1+a e^L sin)":lambda a:np.log1p(a*E)/1.2,"B: tilted, half the slope":lambda a:np.log1p(a*E*np.exp(1.5*c(th)))/2.4,"C: flat plateau with a bump":lambda a:np.log1p(a*E/(1+E*.02))*(.8+.3*np.exp(-4*(th-2)**2))}
        p=(i(1.),mid); base={}
        for nm,far in fam.items():
            U=None
            for a in (.01,.05,.2,.5,1.): U=solve(G,far(a),U)
            base[nm]=U; Cs=[U[i(x),mid]-k*x for x in (2,3,4,5,6,7)]
            print(" ",nm,": u(p)=%.4f; g-kappa s at s=2..7:"%U[p],np.array(Cs),"; sup_mid|u-g-phi| at s=3,5,6:",np.array([np.nanmax(abs(U[i(x)]-U[i(x),mid]-ph)[M]) for x in (3,5,6)]))
        names=list(fam); 
        for x,y in ((0,1),(2,1)):
            w=base[names[x]]-base[names[y]]; print("  diff",names[x][0],"-",names[y][0],": osc over middle angles at s=1,3,5,6:",np.array([np.ptp(w[i(q)][M]) for q in (1,3,5,6)]),"value:",np.array([w[i(q),mid] for q in (1,3,5,6)]),
              "signs on s<=6 strictly one-sided:",bool((w[1:i(6)+1,inn]<=1e-9).all() or (w[1:i(6)+1,inn]>=-1e-9).all()))
        # uniqueness: tune amplitude of B and C so that the value at s=5 middle agrees with A, then compare everywhere for s<=5
        UA=base[names[0]]
        for nm in names[1:]:
            st={'U':base[nm]}
            def h(la):
                st['U']=solve(G,fam[nm](np.exp(la)),st['U']); return st['U'][i(5),mid]-UA[i(5),mid]
            try:
                x0,h0=0.,h(0.); x1=-np.clip(h0*1.5,-1,1); h1=h(x1)
                for _ in range(30):
                    if abs(h1)<1e-8: break
                    x0,h0,x1=x1,h1,x1-np.clip(h1*(x1-x0)/(h1-h0),-1,1); h1=h(x1)
                la=x1; d=st['U']-UA
                print("  same constant via",nm[0],"(a=%.4g): far-end sup diff %.3f; sup|diff| s<=5: %.2e, s<=4: %.2e, s<=2: %.2e"%(np.exp(la),abs(d[-1]).max(),abs(d[:i(5)+1]).max(),abs(d[:i(4)+1]).max(),abs(d[:i(2)+1]).max()))
            except Exception as e: print("  tuning failed",nm,e)
        # family in C, down to small mass: check (8.1) and ordering; 6.6 ratios
        U=None; rows=[]
        for a in (1e-3,1e-2,.1,.2,.4,.7,1.,1.5):
            U=solve(G,fam[names[0]](a),U); rows.append((U[p],U[i(7),mid]-k*7,U.copy()))
        print("  a, u(p), C-estimate at s=7:",[("%.3g"%r[0],"%.3f"%r[1]) for r in rows]," mu,Lam=%.3f,%.3f"%(Qmin,Qmax))
        for r,q in zip(rows[2:],rows[4:]):
            cc=q[1]-r[1]; lo=np.log(np.expm1(Qmin*q[0])/np.expm1(Qmin*r[0]))/Qmin; hi=np.log(np.expm1(Qmax*q[0])/np.expm1(Qmax*r[0]))/Qmax
            print("   (8.1): dC=%.3f should lie in [%.3f , %.3f];"%(cc,min(lo,hi),max(lo,hi)),"ordered:",bool((q[2][1:-1,1:-1]>r[2][1:-1,1:-1]).all()))
        U=base[names[0]]; ut=np.gradient(U,G['xi'],axis=1)*G['ch']; us=np.gradient(U,G['s'],axis=0); e=(th<.02)&(th>1e-5)
        print("  6.6: at s=3,5,7 on 1e-5<theta<.02: max|u_s/u_th|",np.array([abs(us/np.where(ut==0,1,ut))[i(x)][e].max() for x in(3,5,7)]),"min u_th",np.array([ut[i(x)][e].min() for x in(3,5,7)]))
