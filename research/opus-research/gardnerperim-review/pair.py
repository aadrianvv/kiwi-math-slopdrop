# referee: solve  F(rho(1+g)) - F(rho(1-g)) = 0,  g in modes 4,12,20,.. (even degree), unknown (g,a); 80-bit Newton
import sys
from scan import *
def dleg(m,N,x,P):
    ls=m+2*np.arange(N); P1=legall(m,2*N,x)   # all degrees m..m+2N-1
    out=np.zeros_like(P); c2=1-x*x
    for i,l in enumerate(ls):   # (1-x^2)P' = -l x P_l + (2l+1)/... P_{l-1}  (normalised)
        prev=P1[l-m-1] if l>m else 0
        out[i]=(-l*x*P1[l-m]+ (np.sqrt(L(l*l-m*m)*(2*l+1)/L(2*l-1))*prev if l>m else 0))/c2
    return out
def legall(m,K,x):
    c=L(1)/2
    for k in range(1,m+1): c*=L(2*k+1)/L(2*k)
    a=np.sqrt(c)*(1-x*x)**(m//2); b=x*np.sqrt(L(2*m+3))*a; out=[a,b]
    for l in range(m+2,m+K):
        A=np.sqrt(L(4*l*l-1)/L(l*l-m*m)); C=np.sqrt(L((l-1)**2-m*m)/L(4*(l-1)**2-1))
        a,b=b,A*(x*b-C*a); out.append(b)
    return np.array(out[:K])
class Sys:
    def __init__(S,prof,modes,N,ns,nth,J):
        S.modes,S.N=modes,N; x,w=gauss(ns);k=x>0;S.s=x[k];S.w=2*w[k];S.J=J
        S.ph=(np.arange(J)+L(.5))*PI/(4*J); S.nth=nth; S.prof=prof
        S.P0=[2*PI*Pl0(m+2*np.arange(N)) for m in modes]
    def pts(S,s,phi,nth):
        th=(np.arange(nth)+L(.5))*PI/nth; r=np.sqrt(1-s*s); t=r*np.cos(th); tp=-r*np.sin(th); c2=1-t*t
        # nu=(r,0,s) rotated by phi; w=cos(th) e1+sin(th) e2, e1=(-s,0,r), e2=nu x e1=(0,-1,0)
        az=np.arctan2(-np.sin(th),-s*np.cos(th))+phi
        q,q1,q2=S.prof(t); rho=1/q; rhot=-q1/(q*q)
        return t,tp,s/c2,az,rho,rhot
    def basis(S,t,tp,pp,az):
        G=[];H=[]
        for m in S.modes:
            P=leg(m,S.N,t);D=dleg(m,S.N,t,P);c=np.cos(m*az);sn=np.sin(m*az)
            G.append(P*c);H.append(D*tp*c-m*P*sn*pp)
        return np.concatenate(G),np.concatenate(H)
    def length(S,co,c,s,phi,nth,jac=False):
        t,tp,pp,az,rho,rt=S.pts(s,phi,nth); G,H=S.basis(t,tp,pp,az); res=[]
        for sg in (1,-1):
            g=sg*(co@G);h=sg*(co@H); R=rho*(1+g); Rp=rt*tp*(1+g)+rho*h; z=Rp*t+R*tp
            n=np.sqrt(Rp*Rp+R*R+c*z*z); wt=2*PI/nth
            o=[n.sum()*wt]
            if jac:
                dR=(R+c*z*tp)/n; dRp=(Rp+c*z*t)/n
                o+=[sg*wt*(G@(dR*rho+dRp*rt*tp)+H@(dRp*rho)), (z*z/(2*n)).sum()*wt]
            res.append(o)
        return res
    def resid(S,co,a,jac=True):
        c=a*a-1;n=len(S.modes)*S.N; R=np.zeros(n,L);Jm=np.zeros((n,n+1),L)
        for s,w in zip(S.s,S.w):
            J2=a*a*(1-s*s)+s*s; Ps=[leg(m,S.N,np.array([s]))[:,0] for m in S.modes]
            for phi in S.ph:
                p,mi=S.length(co,c,s,phi,S.nth,True); d=(p[0]-mi[0])/2/J2; dj=np.append((p[1]-mi[1])/2, a*(p[2]-mi[2])-(p[0]-mi[0])*a*(1-s*s)/J2)/J2
                v=np.concatenate([2*np.cos(m*phi)/S.J*w*P/q0 for m,P,q0 in zip(S.modes,Ps,S.P0)])
                R+=v*d; Jm+=np.outer(v,dj)
        return R,Jm
def newton(S,co,a,amp,k0,it=8,log=True):
    n=len(co)
    for i in range(it):
        R,Jm=S.resid(co,a); M=np.zeros((n+1,n+1),L);M[:n]=Jm;M[n,k0]=1
        d=solve(lu(M),np.append(R,co[k0]-amp)); co=co-d[:n];a=a-d[n]
        if log: print("  it",i,"|R|=%.2e step=%.2e a=%.17f"%(float(abs(R).max()),float(abs(d).max()),float(a)),flush=True)
        if abs(d).max()<1e-15: break
    return co,a,Jm
