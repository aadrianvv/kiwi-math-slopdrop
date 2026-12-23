"""D_theta of gardnerperim (6.4) in 60-digit arithmetic (python-flint arb, used as multiprecision floats; quadrature and
collocation errors are controlled by refinement, not enclosed).  Independent of check_sign.py."""
import sys
from flint import arb, arb_mat, ctx
ctx.dps=60
def gauss(n):
    r=[arb.legendre_p_root(n,k,weight=True) for k in range(n)]; return [x for x,_ in r],[w for _,w in r]
def run(a,thetas,n,q,beta=arb(1)/5):
    X,W=gauss(q); tau=(arb(1)/2).sqrt(); c=arb(a)**2-1; b=arb(a); L=(b*tau).asinh(); hp=arb.pi()/2
    import math
    G=int(math.log2(a))+9
    def panels(h):
        p=[arb(0)]+[h*arb(2)**-k for k in range(G,0,-1)]; p2=[h-x for x in reversed(p[:-1])]
        return p+p2
    def quad(h):
        P=panels(h); T=[];Z=[]
        for u,v in zip(P[:-1],P[1:]):
            for x,w in zip(X,W): T.append((u+v)/2+(v-u)/2*x); Z.append((v-u)/2*w)
        return T,Z
    al,wa=quad(hp); tt,wt=quad(tau); sa=[x.sin() for x in al]
    def prof(t,th):
        w=t.asin(); r=w/beta; E=(-(r**6)).exp(); g=w**4*E; LL=4/w-6*w**5/beta**6
        g1=g*LL; g2=g*(LL*LL-4/w**2-30*w**4/beta**6); qv=1-th*g; p=-th*g1; pp=-th*g2
        return qv,p,qv+pp,qv-p*w.tan()
    def ker(s2,t2,pr,e): # B/J^2*T4 (without e^{-1/2})
        qv,p,mu,lam=pr; x=e/(1-t2); C2=s2*t2/((1-s2)*(1-t2))
        return qv*(mu*x+lam*(1-x))/((qv*qv+p*p*x+c*e*lam*lam)**3).sqrt()*(1-8*C2*(1-C2))
    def cheb(t):
        x=((b*t).asinh()/L)**2*2-1; T=[arb(1),x]
        for _ in range(n-2): T.append(2*x*T[-1]-T[-2])
        return T
    # value and psi''(0) (in units a^2) of T_{2k}(asinh(bt)/L): T_{2k}(x)=(-1)^k(1-2k^2 x^2+..), x~bt/L
    v0=[arb((-1)**k) for k in range(n)]; d2=[arb((-1)**k*(-4)*k*k)/L**2 for k in range(n)]
    ys=[(arb(2*j+1)*hp/(2*(n-2))).sin() for j in range(n-2)]; zs=[((L*y).sinh()/b)**2 for y in ys]
    base=[[ (z.sqrt()*x) for x in sa] for z in zs]; CB=[[cheb(t) for t in r] for r in base]; PT=[cheb(t) for t in tt]
    def psi(th):
        M=[v0,d2]
        for z,r,cb in zip(zs,base,CB):
            row=[arb(0)]*n; s2=1-z
            for t,al_s,w,T in zip(r,sa,wa,cb):
                K=ker(s2,t*t,prof(t,th),z*(1-al_s*al_s))*w
                row=[u+K*v for u,v in zip(row,T)]
            M.append(row)
        M=arb_mat([[arb(x.mid()) for x in r] for r in M]); R=arb_mat(n,2); R[0,0]=1; R[1,1]=1
        try: s=M.solve(R)
        except ZeroDivisionError: s=M.solve(R,algorithm='approx')
        return [[sum((s[k,j]*T[k] for k in range(n)),arb(0)) for T in PT] for j in range(2)]
    st=psi(arb(0)); out=[]
    for th in thetas:
        ps=psi(th); pr=[prof(t,th) for t in tt]; D=[[arb(0)]*2 for _ in range(2)]
        for i,s in enumerate(tt):
            I=[arb(0),arb(0)]
            for j,t in enumerate(tt):
                e=1-s*s-t*t; K=ker(s*s,t*t,pr[j],e)/e.sqrt()*wt[j]; I=[I[0]+K*ps[0][j],I[1]+K*ps[1][j]]
            for u in range(2):
                for v in range(2): D[u][v]+=st[u][i]*wt[i]*I[v]
        out.append((D[0][0]*D[1][1]-D[0][1]*D[1][0])*arb(a)**4/D[0][0]**2)
    return out
if __name__=='__main__':
    a=int(sys.argv[1]); n=int(sys.argv[2]); q=int(sys.argv[3]); ths=[arb(x)/4 for x in (0,2,4)]
    print(a,n,q,[x.str(8) for x in run(a,ths,n,q)],flush=True)
