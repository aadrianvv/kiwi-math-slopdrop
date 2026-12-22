"""Independent numerics for the referee report (floating point, exploratory).
u in the half-disc {r<1} (strip s=log(1/r) in [0,L]), u=0 on the diameter and at s=0.
Unknown z = exp(b(u - kappa s)), b=A22: it has a finite limit exp(b(C+phi)), smooth up to the edges, so a uniform grid is enough.
Far-end data at s=L are arbitrary multiples/shapes."""
import numpy as np, scipy.sparse as S, scipy.sparse.linalg as sla
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar
def kappa_shoot(A):
    # independent of the closed formula: shoot for phi'' + Q0(M,phi').(M,phi')=0 with phi'->+inf at 0, -inf at pi
    F=lambda M:solve_ivp(lambda t,p:[-M*(np.array([np.cos(t-p[0]),np.sin(t-p[0])])@A@np.array([np.cos(t-p[0]),np.sin(t-p[0])]))],(0,np.pi),[np.pi/2],rtol=1e-11,atol=1e-12)
    g=lambda M:F(M).y[0,-1]+np.pi/2
    M=brentq(g,1e-3,20); return M
def phi(A,k,th):
    f=lambda t,p:[-k*(np.array([np.cos(t-p[0]),np.sin(t-p[0])])@A@np.array([np.cos(t-p[0]),np.sin(t-p[0])]))]
    s=solve_ivp(f,(0,np.pi),[np.pi/2],dense_output=True,rtol=1e-11,atol=1e-12)
    tt=np.linspace(1e-4,np.pi-1e-4,200001); d=k*np.tan(s.sol(tt)[0]); c=np.concatenate([[0],np.cumsum((d[1:]+d[:-1])/2*(tt[1]-tt[0]))])
    P=np.interp(th,tt,c); return P-np.interp(np.pi/2,tt,c)
class Prob:
    def __init__(o,A,L=9.,ns=360,nt=160,pert=0.5):
        o.A=A;o.b=b=A[1,1]; l=np.linalg.eigvalsh(A); o.k=kappa_shoot(A); o.kf=brentq(lambda k:(1+k*l[0])*(1+k*l[1])-4,0,50)
        o.s=np.linspace(0,L,ns+1); o.t=np.linspace(0,np.pi,nt+1); o.n=(ns+1,nt+1); N=(ns+1)*(nt+1); o.N=N
        ix=np.arange(N).reshape(o.n); o.I=I=ix[1:-1,1:-1].ravel(); m=I.size; r=np.arange(m); hs=o.s[1]; ht=o.t[1]
        M=lambda c:S.csr_matrix((np.concatenate([np.full(m,v) for v,_ in c]),(np.tile(r,len(c)),np.concatenate([I+d for _,d in c]))),(m,N))
        w=nt+1; o.Ds=M([(.5/hs,w),(-.5/hs,-w)]); o.Dt=M([(.5/ht,1),(-.5/ht,-1)])
        o.Lp=M([(1/hs**2,w),(1/hs**2,-w),(1/ht**2,1),(1/ht**2,-1),(-2/hs**2-2/ht**2,0)]); o.E=M([(1.,0)])
        T=np.tile(o.t[1:-1],ns-1); SS=np.repeat(o.s[1:-1],nt-1); er=np.array([np.cos(T),np.sin(T)]); et=np.array([-np.sin(T),np.cos(T)])
        f=1+pert*np.exp(-SS)*np.sin(T)*np.cos(3*T); q=lambda x,y:np.einsum('in,ij,jn->n',x,A,y)*f
        o.q=(q(er,er)/b-1,-q(er,et)/b,q(et,et)/b-1); o.ix=ix
    def solve(o,far,z0=None):
        b,k=o.b,o.k*o.b; z=np.zeros(o.N).reshape(o.n); decay=np.exp(-k*o.s)
        z[:]=decay[:,None]+(1-np.exp(-2*o.s))[:,None]*far[None,:]*(np.sin(o.t)>=0)
        z[0]=1; z[:,0]=z[:,-1]=decay; z[-1]=far; z[-1,0]=z[-1,-1]=decay[-1]; z=z.ravel(); a11,a12,a22=o.q
        for it in range(60):
            y=o.E@z; p=k+(o.Ds@z)/y; q=(o.Dt@z)/y
            R=o.Lp@z+2*k*(o.Ds@z)+k*k*y+y*(a11*p*p+2*a12*p*q+a22*q*q)
            G=a11*p*p+2*a12*p*q+a22*q*q; gp=2*(a11*p+a12*q); gq=2*(a12*p+a22*q)
            J=o.Lp+2*k*o.Ds+k*k*o.E+S.diags(G-gp*(p-k)-gq*q)@o.E+S.diags(gp)@o.Ds+S.diags(gq)@o.Dt
            d=sla.spsolve(J.tocsr()[:,o.I].tocsc(),-R); neg=d<0; st=1.
            if neg.any(): st=min(1,.8*np.min(-y[neg]/d[neg]))
            z[o.I]+=st*d
            if st==1 and np.abs(d/z[o.I]).max()<1e-10: break
        o.err=np.abs(d/z[o.I]).max(); return np.log(z.reshape(o.n))/b+o.k*o.s[:,None]
if __name__=='__main__':
    for A in (np.diag([1.,4.]),np.array([[2.,.7],[.7,1.]]),np.diag([3.,3.])):
        P=Prob(A); # range of the factor 1+pert*exp(-s) sin(t)cos(3t), pert=.5
        tt=np.linspace(0,np.pi,4001); fr=1+.5*np.sin(tt)*np.cos(3*tt); mu,La=np.linalg.eigvalsh(A)[0]*fr.min(),np.linalg.eigvalsh(A)[1]*fr.max(); ph=phi(A,P.k,P.t[1:-1])
        print('A=',A.tolist(),'kappa: shooting %.8f, formula %.8f'%(P.k,P.kf))
        prof=np.zeros(P.t.size); prof[1:-1]=np.exp(P.b*ph); mid=P.t.size//2; sols=[]
        for name,far in (('profile',prof),('sin, tilted',2*np.sin(P.t)*(1+.4*np.cos(P.t))),('sin^3',.3*np.sin(P.t)**3+.02*np.sin(P.t))):
            u=P.solve(far); sols.append(u); hs=P.s[1]
            j=[int(round(x/hs)) for x in (1,2,3,4,5,6,7)]; J=np.sin(P.t)>.3
            print('  far data %-12s upd %.0e'%(name,P.err),' u_s:',[round(float((u[i+1,mid]-u[i-1,mid])/2/hs),4) for i in j])
            C=[float(u[i,mid]-P.k*P.s[i]) for i in j]; D=[float(np.abs(u[i,J]-u[i,mid]-np.interp(P.t[J],P.t[1:-1],ph)).max()) for i in j]
            print('     g-kappa s:',np.round(C,4),' profile error:',np.round(D,4))
        for a,c in ((0,1),(0,2)):
            w=sols[a]-sols[c]; i=int(round(4/hs)); print('  difference one-signed inside:',bool((w[1:-1,1:-1]>0).all() or (w[1:-1,1:-1]<0).all()),' mid value s=4: %.4f'%w[i,mid],
              ' max slice |w| at s=2,4,6 %s'%np.round([np.abs(w[int(round(x/hs))]).max() for x in (2,4,6)],4))
            hi,lo=(sols[a],sols[c]) if w[i,mid]>0 else (sols[c],sols[a]); cc=abs(w[i,mid]); i1=int(round(1/hs))
            print('    statement 3 bounds at s=1, mid angle: %.4f <= %.4f <= %.4f'%tuple([np.log1p(np.exp(mu*cc)*np.expm1(mu*lo[i1,mid]))/mu,hi[i1,mid],np.log1p(np.exp(La*cc)*np.expm1(La*lo[i1,mid]))/La]))
        if np.allclose(A,A[0,0]*np.eye(2)):
            Q=Prob(A,pert=0.); far=np.zeros(P.t.size); X=lambda s,t:np.log1p(5*2*np.sinh(s)*np.sin(t))/3
            ue=X(Q.s[:,None],Q.t[None,:]); u=Q.solve(np.exp(3*(ue[-1]-Q.k*Q.s[-1]))); print('  exact isotropic solution (half-disc, w=1+a(1/r-r)sin): max error %.1e'%np.abs(u-ue).max())
