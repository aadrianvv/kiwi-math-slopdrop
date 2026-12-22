"""Floating point illustration only (the proof does not use it).
Solve u_tt+u_yy+A u_t^2+2B u_t u_y+C u_y^2=0 on [0,T]x[0,omega], u_y=0 at y=0,omega, with end data at t=0 and t=T
taken from the quasi-stationary two-slope ansatz; print slopes in t at two angles away from theta0 and the peak of u_y.
A(y)=m+cos 2(y-psi), B=-A'/2, C(y)=A(y+pi/2), theta0 = zero of C with C'>0."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, sys
from slopes import slopes
om=np.pi; m=.55; th0=2.551
T=float(sys.argv[1]) if len(sys.argv)>1 else 10.
psi=th0-np.pi/2+np.arccos(-m)/2
s1=slopes(m,psi,0,th0-np.pi/2,th0,1); s2=slopes(m,psi,th0-np.pi/2,om,om-th0,1)
print("theta0=%.4f s1="%th0,s1,"s2=",s2); s1=s1[0]; s2=s2[0]
# graded grid in y: y=th0+w*sinh(xi)
def grid(n,w=.05):
    a=np.arcsinh(-th0/w); b=np.arcsinh((om-th0)/w)
    y=th0+w*np.sinh(np.linspace(a,b,n)); y[0]=0; y[-1]=om; return y
def D1D2(x,neu):
    n=len(x); d1=sp.lil_matrix((n,n)); d2=sp.lil_matrix((n,n))
    for i in range(1,n-1):
        a=x[i]-x[i-1]; b=x[i+1]-x[i]
        d1[i,i-1]=-b/(a*(a+b)); d1[i,i]=(b-a)/(a*b); d1[i,i+1]=a/(b*(a+b))
        d2[i,i-1]=2/(a*(a+b)); d2[i,i]=-2/(a*b); d2[i,i+1]=2/(b*(a+b))
    if neu:
        a=x[1]-x[0]; d2[0,0]=-2/a**2; d2[0,1]=2/a**2
        a=x[-1]-x[-2]; d2[n-1,n-1]=-2/a**2; d2[n-1,n-2]=2/a**2
    return d1.tocsr(),d2.tocsr()
ny=241; nt=int(16*T)+1
y=grid(ny); t=np.linspace(0,T,nt)
dt1,dt2=D1D2(t,False); dy1,dy2=D1D2(y,True)
It,Iy=sp.identity(nt),sp.identity(ny)
Dt=sp.kron(dt1,Iy).tocsr(); Dy=sp.kron(It,dy1).tocsr(); L=(sp.kron(dt2,Iy)+sp.kron(It,dy2)).tocsr()
Y=np.tile(y,nt); A=m+np.cos(2*(Y-psi)); B=np.sin(2*(Y-psi)); C=m-np.cos(2*(Y-psi))
inner=np.zeros((nt,ny),bool); inner[1:-1]=True; inner=inner.ravel(); idx=np.where(inner)[0]
# quasi-stationary profiles: 1/H=p, p'=C+2B sigma p+A sigma^2 p^2, p(theta0)=eps, sigma chosen so that H=0 at the side
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
AA=lambda x:m+np.cos(2*(x-psi)); Phi0=np.arctan
def zeta(sig,eps,end,ev=None):            # zeta=arctan(H/sig), zeta'=-1... theta-zeta=Y, Y'=1+sig*A(Y)
    Y0=th0-np.arctan2(1/eps,sig) if sig>0 else None
    r=solve_ivp(lambda x,Y:1+sig*AA(Y),(th0,end),[Y0],rtol=1e-10,atol=1e-12,t_eval=ev); return r
def sig_of(eps,end,s0):
    f=lambda q:zeta(q,eps,end).y[0,-1]-end
    d=.02
    while f(s0-d)*f(s0+d)>0: d*=1.4
    return brentq(f,s0-d,s0+d,xtol=1e-11)
def prof(eps):
    sl=sig_of(eps,0.,s1); sr=sig_of(eps,om,s2); H=np.zeros(ny)
    R=y>=th0; r=zeta(sr,eps,om,y[R]); H[R]=sr*np.tan(y[R]-r.y[0]); 
    Lf=y<th0; r=zeta(sl,eps,0.,y[Lf][::-1]); H[Lf]=(sl*np.tan(y[Lf][::-1]-r.y[0]))[::-1]
    P=np.concatenate([[0],np.cumsum((H[1:]+H[:-1])/2*np.diff(y))]); return sl,sr,P
es=np.geomspace(.3,.002,28); tab=[prof(e) for e in es]
Js=np.array([q[2][-1] for q in tab]); sL=np.array([q[0] for q in tab]); sR=np.array([q[1] for q in tab]); PP=np.array([q[2] for q in tab])
J=np.zeros(nt); S=np.zeros(nt); J[0]=J0=Js[0]
for k in range(nt-1):
    a_=np.interp(J[k],Js,sL); b_=np.interp(J[k],Js,sR); J[k+1]=J[k]+(b_-a_)*t[1]; S[k+1]=S[k]+a_*t[1]
print("J range",J[0],J[-1],"table max",Js[-1]); print("eps, sigma_left, sigma_right:",[(round(e,4),round(a,3),round(b,3)) for e,a,b in zip(es[::7],sL[::7],sR[::7])])
u=np.array([S[k]+np.array([np.interp(J[k],Js,PP[:,i]) for i in range(ny)]) for k in range(nt)]).ravel(); u0=u.reshape(nt,ny).copy()
def res(u): ut=Dt@u; uy=Dy@u; return L@u+A*ut**2+2*B*ut*uy+C*uy**2,ut,uy
for lam in [1.]:
    for it in range(40):
        ut=Dt@u; uy=Dy@u
        R=(L@u+lam*(A*ut**2+2*B*ut*uy+C*uy**2))[idx]
        Jm=(L+lam*(sp.diags(2*A*ut+2*B*uy)@Dt+sp.diags(2*B*ut+2*C*uy)@Dy)).tocsr()[idx][:,idx].tocsc()
        d=sla.spsolve(Jm,-R); nr=np.abs(R).max(); a=1.
        while a>1e-3:
            v=u.copy(); v[idx]+=a*d
            vt=Dt@v; vy=Dy@v
            if np.linalg.norm((L@v+lam*(A*vt**2+2*B*vt*vy+C*vy**2))[idx])<np.linalg.norm(R)*(1-.1*a): break
            a/=2
        u[idx]+=a*d
        if np.abs(d).max()<1e-9: break
    print("lam",lam,"iterations",it+1,"max step",np.abs(d).max(),"max residual",nr)
U=u.reshape(nt,ny)
il=np.argmin(abs(y-1.2)); ir=ny-1
print("  t   u_t(y=%.2f) [s1=%.3f]  u_t(y=omega) [s2=%.3f]   jump    max u_y   max u_y/jump^2"%(y[il],s1,s2))
h=t[1]
for tt in np.linspace(0,T,11)[1:-1]:
    k=int(round(tt/h)); g=(U[k,1:]-U[k,:-1])/np.diff(y); Jn=U[k,ir]-U[k,0]
    print("%5.2f  %.4f   %.4f   %.3f   %.3f   %.4f"%(t[k],(U[k+1,il]-U[k-1,il])/(2*h),(U[k+1,ir]-U[k-1,ir])/(2*h),Jn,g.max(),g.max()/Jn**2))
print("predicted max u_y / jump^2 -> kappa/(2 pi^2) =",2*np.sqrt(1-m*m)/(2*np.pi**2))
print("max |numerical solution - quasi-stationary ansatz| =",np.abs(U-u0).max())
