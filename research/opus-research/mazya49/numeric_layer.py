"""Floating point illustration only (the proof does not use it).
Solve u_tt+u_yy+A u_t^2+2B u_t u_y+C u_y^2=0 on [0,T]x[0,omega], u_y=0 at y=0,omega, with u=0 at t=0 and a
bridged two-slope datum at t=T; print slopes in t at two angles away from theta0 and the peak of u_y.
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
kap=2*np.sqrt(1-m*m)
def br(tt):                               # arctan bridge with the Lorentzian width 2 pi/(kappa*jump)
    w=2*np.pi/(kap*max((s2-s1)*tt,2.)); f=np.arctan((y-th0)/w); return (f-f[0])/(f[-1]-f[0])
u=np.array([s1*tt+(s2-s1)*tt*br(tt) for tt in t]).ravel()
def res(u): ut=Dt@u; uy=Dy@u; return L@u+A*ut**2+2*B*ut*uy+C*uy**2,ut,uy
for lam in [.1,.25,.45,.6,.7,.8,.85,.9,.93,.96,.98,1.]:            # continuation in the size of the nonlinearity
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
    k=int(round(tt/h)); g=(U[k,1:]-U[k,:-1])/np.diff(y); J=U[k,ir]-U[k,il]
    print("%5.2f  %.4f   %.4f   %.3f   %.3f   %.4f"%(t[k],(U[k+1,il]-U[k-1,il])/(2*h),(U[k+1,ir]-U[k-1,ir])/(2*h),J,g.max(),g.max()/J**2))
print("predicted max u_y / jump^2 -> kappa/(2 pi^2) =",2*np.sqrt(1-m*m)/(2*np.pi**2))
