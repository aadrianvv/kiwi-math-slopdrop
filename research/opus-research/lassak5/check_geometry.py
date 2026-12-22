#!/usr/bin/env python3
"""Floating-point test of every lemma of PROOF.md on actual reduced spherical polygons
(EVIDENCE ONLY, not part of the proof).  usage: check_geometry.py [seed] [polygons per case]"""
import numpy as np, sys
from scipy.optimize import least_squares
seed=int(sys.argv[1]) if len(sys.argv)>1 else 0; NP=int(sys.argv[2]) if len(sys.argv)>2 else 25
rng=np.random.default_rng(seed)
P3=np.pi/3; s0=.5*np.arcsin(1/3); s1=np.sqrt(2)/8
x_=lambda p:3*np.tan(p/2)**2
S=lambda p:p-4/3*np.arccos(np.sqrt(np.cos(p)))
def s_of(p,w): return .5*np.arcsin(np.clip(np.sin(w)*np.tan(p/2)**2,-1,1))
def F(p,w): return 2*np.arctan(np.sqrt(np.tan(w/2)*np.tan(s_of(p,w))))
def Rot(ax,t):
    a=ax/np.linalg.norm(ax); K=np.array([[0,-a[2],a[1]],[a[2],0,-a[0]],[-a[1],a[0],0]]); return np.eye(3)+np.sin(t)*K+(1-np.cos(t))*K@K
dist=lambda a,b:np.arctan2(np.linalg.norm(np.cross(a,b)),a@b)
def chain(ph,w):
    """positions: chord midpoint m, direction d (unit tangent), pole N=m x d"""
    n=len(ph); s=s_of(ph,w); m=np.array([1.,0,0]); d=np.array([0,1.,0]); fr=[]; o=[]
    for j in range(n):
        sg=(-1)**j; N=np.cross(m,d); fr.append((m,d,N))
        T=Rot(N,sg*s[j]); oj=T@m; dj=T@d; R=Rot(oj,ph[j]); d2=R@dj; N2=np.cross(oj,d2)
        T2=Rot(N2,sg*s[j]); m=T2@oj; d=T2@d2; o.append(oj)
    return fr,np.array(o),(m,d)
def closure(ph,w):
    fr,o,(m,d)=chain(ph,w); return np.concatenate([m-fr[0][0],d+fr[0][1]])
def sample(n,w,near=False):
    for _ in range(12):
        a=rng.choice([.3,.6,1.5,6]); p=rng.dirichlet(np.ones(n)*a)*np.pi
        if near:                                     # near the regular triangle, arbitrary gap parities
            mu=10**rng.uniform(-3,-.15); p=rng.dirichlet(np.ones(n)*.5)*mu; i=np.array([0,1,2]) if rng.random()<.4 else (np.array([0,1,n-1]) if rng.random()<.3 else rng.choice(n,3,replace=False))
            p[i]=P3-rng.dirichlet(np.ones(3)*3)*mu
        if p.max()>1.2: continue
        r=least_squares(lambda q:closure(q,w),p,xtol=1e-15,ftol=1e-15,gtol=1e-15,max_nfev=40)
        if np.abs(r.fun).max()<1e-12 and r.x.min()>1e-5 and r.x.max()<1.5: return r.x
    return None
def Wbound(ph):
    """the explicit bound W of Lemma 11 (even gaps)"""
    f=np.sort(ph)[::-1]; mu=f[3:].sum(); f=f[:3]; x=x_(f); m=min(f[2],mu); r=x_(m)/m
    th=r*mu*(1+mu/2); e=mu*(2*r+x[1]+r*mu); tau=mu*(2*r+x[2]+r*mu); h=lambda c,t:c*c+2*c*t+4/3*t*t
    pr=[(0,1),(0,2),(1,2)]
    big=sum(f[i]*f[j]*(x[i]-x[j])**2 for i,j in pr)+2*e*max(f[i]*f[j]*(x[i]-x[j]) for i,j in pr)+f[0]*f[1]*e*e
    g=[f[0]*h(x[0],th)+f[1]*h(x[1],th)+f[2]*h(2*x[1]-x[2],tau), f[0]*h(x[0],tau)+f[1]*h(x[1],th)+f[2]*h(x[2],th), f[0]*h(x[0],th)+f[1]*h(x[1],tau)+f[2]*h(x[2],th)]
    return big+mu*max(g)+2*mu**2*th**2+4/3*mu**2*(x[0]+th)**2
worst={}
def rec(k,v): worst[k]=max(worst.get(k,-9e9),v)
cnt=0; parity={"even":0,"bad":0}
for w in (.05,.4,.9,1.3,1.5,1.5705):
  for n in (5,7,9):
    for it in range(2*NP):
        ph=sample(n,w,it>=NP)
        if ph is None: continue
        cnt+=1; fr,o,_e=chain(ph,w); s=s_of(ph,w); Phi=ph.sum(); E=Phi-np.pi
        # vertices: chord j has v at signed offset -(-1)^j w/2 , foot t at +(-1)^j w/2
        v=[];t=[]
        for j,(m,d,N) in enumerate(fr):
            sg=(-1)**j; v.append(Rot(N,-sg*w/2)@m); t.append(Rot(N,sg*w/2)@m)
        # cyclic order around the boundary: chord order j <-> vertex j(n+1)/2 mod n
        order=[None]*n
        for j in range(n): order[(j*(n+1)//2)%n]=j
        V=[v[j] for j in order]; TT=[t[j] for j in order]
        c=sum(V); c/=np.linalg.norm(c)
        per=0
        for i in range(n):
            a,b=V[(i+(n-1)//2)%n],V[(i+(n+1)//2)%n]; q=np.cross(a,b); q/=np.linalg.norm(q)
            per+=dist(a,b); rec("vertex-to-side distance = w",abs(abs(np.arcsin(q@V[i]))-w))
            rec("foot inside side",dist(a,TT[i])+dist(TT[i],b)-dist(a,b)); rec("convex",max(-(q@z)*np.sign(q@c) for z in V))
        rec("perimeter = 2 sum F",abs(per-2*F(ph,w).sum()))
        Lt=6*F(P3,w); rec("THEOREM: L/L_triangle",per/Lt); rec("phi_j - pi/3",ph.max()-P3)
        rec("E/(1.036pi-pi) (Lemma 7)",E/(.0360*np.pi)); rec("-E",-E)
        sl=(ph-F(ph,w)*P3/F(P3,w)); rec("Lemma 2: S - slack_w",(S(ph)-sl).max())
        X=x_(ph).sum(); rec("s_j - s0 x_j",(s-s0*x_(ph)).max())
        dd=np.array([[dist(o[i],o[k]) for k in range(n)] for i in range(n)])
        V2=.5*(np.outer(ph,ph)*dd**2).sum(); rec("Lemma 6: Phi^2-pi^2 - sum phi phi d^2",Phi**2-np.pi**2-V2)
        # Lemma 5 for random p
        p=sum(rng.random()*oj for oj in o); p/=np.linalg.norm(p)
        rec("Lemma 5: sum phi cos r - pi",(ph*(o@p)).sum()-np.pi)
        rec("cap: E - Phi(1-cos(sum s/2))",E-Phi*(1-np.cos(s.sum()/2)))
        # unrolling, all pairs, both directions (lift)
        sig=lambda j:(-1)**(j%2)
        for i in range(n):
            for k in range(i+1,i+n):
                z=[0.]
                for l in range(i+1,k+1): z.append(z[-1]+sig(l)*(s[l%n]-s[(l-1)%n]))
                z=np.array(z); mid=[ph[l%n] for l in range(i+1,k)]
                rec("Lemma 9 unrolling",dd[i,k%n]-abs(z[-1])-sum(f*abs(z[-1]-zz) for f,zz in zip(mid,z[1:-1])))
        # planar closure in gnomonic chart centred at mean of o: |sum sigma s c e| <= tan^2 R sum s
        p=o.mean(0); p/=np.linalg.norm(p); R=max(dist(p,oj) for oj in o)
        e1=np.cross(p,[.3,.5,.8]); e1/=np.linalg.norm(e1); e2=np.cross(p,e1)
        th=[]
        for (m,d,N) in fr:
            q=np.array([d@e1*(m@p)-(m@e1)*(d@p), d@e2*(m@p)-(m@e2)*(d@p)]); th.append(np.arctan2(q[1],q[0]))
        th.append(th[0]+np.pi); Lam=[(th[j+1]-th[j]+np.pi)%(2*np.pi)-np.pi for j in range(n)]
        if sum(Lam)<0: Lam=[-l for l in Lam]
        rec("sum Lambda = pi",abs(sum(Lam)-np.pi))
        rec("Lambda<=phi/cosR",max(l-f/np.cos(R) for l,f in zip(Lam,ph))); rec("Lambda>=phi cosR",max(f*np.cos(R)-l for l,f in zip(Lam,ph)))
        acc=0;z=0
        for j in range(n): z+=(-1)**j*s[j]*np.cos(Lam[j]/2)*np.exp(1j*(acc+Lam[j]/2)); acc+=Lam[j]
        rec("closure - tan^2R sum s",abs(z)-np.tan(R)**2*s.sum())
        rec("E / sum S (must be <1)",E/S(np.minimum(ph,P3)).sum())
        top=np.sort(np.argsort(-ph)[:3]); g=[(top[1]-top[0]-1)%2,(top[2]-top[1]-1)%2,(n-top[2]+top[0]-1)%2]
        if sum(g)==0: rec("Lemma 11: (sum phi phi d^2)/(s1^2 W) (<=1)",V2/s1**2/Wbound(ph))
        if X>=2.12: parity["even" if sum(g)==0 else "bad"]+=1
print("polygons tested:",cnt,"  gap parity when X>=2.12:",parity)
for k,vv in worst.items(): print(f"  max of {k:45s} {vv: .3e}")
