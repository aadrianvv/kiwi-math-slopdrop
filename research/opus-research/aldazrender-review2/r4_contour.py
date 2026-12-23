# R^4: {2z=x1^2+x2^2-1} x R, double contour of Prop. 9; phi_n through 1F1 (python-flint), n,k,kappa arbitrary
import sys,time,math
from flint import acb,arb,ctx,fmpq
PREC=230; ctx.prec=PREC; J=acb(0,1); pi=arb.pi()
def phi(n,p,s,lam,ze):
    c=J*ze/2; b=acb(n)+acb(p)/2
    return (c*s).exp()*(-2*c*s).hypgeom_1f1(b/2+lam/(8*c),b)
def me(n,k,ka,p):
    out=[]
    for e in range(ka//2+1):
        f={(k,ka):1}
        for _ in range(k+2*e):
            g={}
            for (a,b),c in f.items():
                if a>0: g[(a-1,b)]=g.get((a-1,b),0)-c*(4*a*(a-1)+2*(2*n+p)*a)
                if b>1: g[(a+1,b-2)]=g.get((a+1,b-2),0)-c*b*(b-1)
            f=g
        out.append((k+2*e,ka-2*e,f.get((0,ka-2*e),0)*math.factorial(ka-2*e)))
    return out
def gl(n):
    r=[]
    for i in range(n): x,w=arb.legendre_p_root(n,i,weight=True); r.append((x.mid(),w.mid()))
    return r
class P4:
    def __init__(s,n,k,ka,C1,rz,nz,na=50,dig=24,p=2):
        s.n,s.p=n,p; K=arb(n+2*k+ka+p+1); Kf=float(K); La=arb(C1)*K*K; s.m=me(n,k,ka,p); th=2*pi/3; X=gl(na); P=[]
        cis=lambda a:(J*acb(a)).exp()
        ex=C1*Kf+3*math.sqrt(C1)*Kf; pan=max(1,int(ex*2.1/2/(na/6))+1); h=2*th/pan
        for a in range(pan):
            for x,w in X: l=La*cis(-th+(a+(x+1)/2)*h); P.append((l,l*J*w*h/2))
        L=arb(0.6*na)*K; R=int(2*(dig*2.31+20)/(0.6*na))+2
        for a in range(R):
            for x,w in X:
                r=La+(a+(x+1)/2)*L
                for sg in (1,-1): e=cis(sg*th); P.append((r*e,sg*e*w*L/2))
        W=[]
        for l,w in P:
            row=[]; t=acb(1);S=acb(1);Tj={0:S}
            for i in range(1,s.m[-1][0]+1): t=t*(-l/K)/i; S+=t; Tj[i]=S
            ee=(l/K).exp()*w/(2*J*pi)
            for j,_,_ in s.m: row.append(ee*Tj[j]*l**(-j-1))
            W.append(row)
        s.N=[]; s.cnt=len(P)*nz; one=arb(1)
        for a in range(nz):
            z=arb(rz)*K*cis(pi*(2*a+1)/(2*nz)); zp=[mm*z**(-i)/nz for _,i,mm in s.m]
            s.N.append((z,[(l,(sum((zp[e]*W[q][e] for e in range(len(zp))),acb(0))/phi(n,p,one,-l,z)).mid()) for q,(l,_) in enumerate(P)]))
    def rs(s,R,S):   # [zeta -> integral over Gamma], reusable for every t
        return [(z,sum((w*phi(s.n,s.p,R,-l,z)*phi(s.n,s.p,S,l,z) for l,w in L),acb(0))) for z,L in s.N]
    def g(s,V,t): return sum(((z*t).exp()*v for z,v in V),acb(0)).real
if __name__=="__main__":
    d=lambda v:"%.2e"%float(abs(v).mid()); q=lambda a:arb(fmpq(a,100)); h=arb(10)**-8
    CS=((1,1,2,1.0,.3,14),(1,1,2,8.0,1.0,40),(3,0,5,1.0,.3,14),(2,2,8,1.0,.3,16),(6,3,8,.7,.25,18),(8,5,10,.6,.25,20),(4,6,16,.6,.25,22))
    for c in sys.argv[1:]:
        n,k,ka,C1,rz,nz=CS[int(c)]; t0=time.time(); G=P4(n,k,ka,C1,rz,nz); N=n+2*k+ka
        def at(x1,x2,z): 
            a=(z*z+x1*x1+x2*x2).sqrt(); return (acb(x1,x2)**n).real,G.rs(a-z,a+z)
        y1,y2,t=q(70),q(-45),q(60); S=y1*y1+y2*y2; Y,V=at(y1,y2,(S-1)/2); tr=Y*G.g(V,t)-Y*S**k*t**ka
        P=[q(35),q(20),q(45)]; T=q(50); Y,V=at(*P); v=Y*G.g(V,T); L=Y*(G.g(V,T+h)+G.g(V,T-h))-8*v
        if C1<2:
            for i in range(3):
                for sg in (1,-1): Q=list(P);Q[i]=Q[i]+sg*h; Y,VV=at(*Q); L+=Y*G.g(VV,T)
        sup=[]
        for A in (1,2):
            b=arb(0)
            for c1,c2 in (((50,-50),(0,80),(70,10)) if C1<2 else ()):
                tt=A*q(c2); rho=(A*A-tt*tt).sqrt(); z=rho*q(c1); Y,VV=at((rho*rho-z*z).sqrt(),arb(0),z); b=max(b,abs(Y*G.g(VV,tt)).mid())
            sup.append("%.3f"%float(b**(arb(1)/N)))
        print("P4 (n,k,kappa)=",(n,k,ka),"deg",N,"C1",C1,"|zeta|/K",rz,"nodes",G.cnt,"trace err",d(tr),"value %.12e"%float(v.mid()),"Lap",d(L/h**2) if C1<2 else "-","sup^(1/N) A=1,2:",*sup,"%.0fs"%(time.time()-t0),flush=True)
