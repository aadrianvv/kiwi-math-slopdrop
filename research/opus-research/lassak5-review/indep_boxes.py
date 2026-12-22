#!/usr/bin/env python3
"""Independent check of the inequalities behind Lemmas 10 and 11 of lassak5/PROOF.md.
Written from the text, not from verify_boxes.py.  Differences:
 * coordinates (phi1,phi2,phi3,E) with mu = pi+E-phi1-phi2-phi3 (the author uses e_i, mu and E=mu-sum e_i);
 * numpy double intervals, every elementary operation inflated outward by 1e-13 relative + 1e-15 absolute
   (assumes only that numpy's sqrt/tan/cos/arccos are accurate to that level, ~400 ulp);
 * Lemma 10: the angle a of (7.2) is a FIFTH VARIABLE running over its whole interval, so the
   'minimum at an endpoint' argument is not used; and y_Z,y_A,y_B range independently in their intervals.
usage: indep_boxes.py P|I [slack]    (slack multiplies the bad side; >1 = stronger statement)"""
import numpy as np, sys
def up(v): return v+np.abs(v)*1e-13+1e-15
def dn(v): return v-np.abs(v)*1e-13-1e-15
class I:                                    # interval vector
    def __init__(s,l,h=None): s.l=np.asarray(l,float); s.h=s.l if h is None else np.asarray(h,float)
    def __add__(s,o): o=w(o); return I(dn(s.l+o.l),up(s.h+o.h))
    __radd__=__add__
    def __neg__(s): return I(-s.h,-s.l)
    def __sub__(s,o): return s+(-w(o))
    def __rsub__(s,o): return w(o)-s
    def __mul__(s,o):
        o=w(o); p=np.stack(np.broadcast_arrays(s.l*o.l,s.l*o.h,s.h*o.l,s.h*o.h)); return I(dn(p.min(0)),up(p.max(0)))
    __rmul__=__mul__
def w(o): return o if isinstance(o,I) else I(o)
def mono(f,a,inc=True):
    l,h=f(a.l),f(a.h); return I(dn(l),up(h)) if inc else I(dn(h),up(l))
def imin(a,b): return I(np.minimum(a.l,b.l),np.minimum(a.h,b.h))
def imax(a,b): return I(np.maximum(a.l,b.l),np.maximum(a.h,b.h))
P3=np.pi/3; PIi=I(dn(np.pi),up(np.pi)); s0=np.arcsin(1/3)/2; K=I(1.,up(6*s0))
clipphi=lambda a:I(np.clip(a.l,0,P3+1e-13),np.clip(a.h,0,P3+1e-13))
def cosI(a): return mono(lambda t:np.cos(np.clip(t,0,np.pi)),a,False)      # only for angles known to lie in [0,pi]
def xx(a): return mono(lambda t:3*np.tan(t/2)**2,a)
def Sf(t): return t-4/3*np.arctan(np.sqrt(2.)*np.sin(t/2)/np.sqrt(np.cos(t)))   # = t-(4/3)arccos sqrt(cos t), stable near 0
def SI(a): # concave: min at an end; max by 1/2-Lipschitz bound from the midpoint (|S'|<=0.21)
    m=(a.l+a.h)/2; return I(np.maximum(0,np.minimum(Sf(a.l),Sf(a.h))-1e-13),Sf(m)+.21*(a.h-a.l)/2+1e-13)
def rr(t): t=np.maximum(t,1e-300); return np.where(t<1e-6,.75*t*(1+1e-6),3*np.tan(t/2)**2/t)     # x(t)/t
def Sr(t): t=np.maximum(t,1e-300); return np.where(t<1e-4,Sf(1e-4)/1e-4,Sf(t)/t)                  # lower bound of S(t)/t, decreasing
def prep(B):
    ph=[clipphi(I(B[:,2*i],B[:,2*i+1])) for i in range(3)]; E=I(B[:,6],B[:,7])
    raw=[I(B[:,2*i],B[:,2*i+1]) for i in range(3)]
    mu=PIi+E-raw[0]-raw[1]-raw[2]; dead=mu.h<=0
    dead|=(raw[0].h<raw[1].l)|(raw[1].h<raw[2].l)
    mu=I(np.maximum(mu.l,0),np.maximum(mu.h,0)); m=imin(ph[2],mu)
    x=[xx(p) for p in ph]; r=I(0*m.h,up(rr(m.h))); srl=dn(Sr(np.minimum(m.h,P3)))
    Xh=(x[0]+x[1]+x[2]+I(r.h)*I(mu.h)).h; Xh=np.minimum(Xh,3.11)
    dead|=Xh<2.12
    R=up(up(s0)*Xh/2); capE=up(up(np.pi+.1132)*up(1-np.cos(R))); dead|=E.l>capE
    LS=sum((SI(p) for p in ph),I(0.)).l; LS=dn(LS+dn(mu.l*np.maximum(srl,0))); dead|=E.h<LS
    return ph,x,E,mu,r,Xh,R,LS,dead
def h(c,t): return c*c+2*(c*t)+up(4/3)*(t*t)
def certI(B,slack):
    ph,x,E,mu,r,Xh,R,LS,dead=prep(B)
    U=lambda a:I(a.h)
    p=[U(a) for a in ph]; X=[U(a) for a in x]; M=U(mu); r=U(r)
    pd=lambda a,b:I(np.maximum((a-b).h,0))
    c12,c13,c23=pd(x[0],x[1]),pd(x[0],x[2]),pd(x[1],x[2]); c3=pd(2*x[1],x[2])
    th=r*M*(1+.5*M); e=M*(2*r+X[1]+r*M); ta=M*(2*r+X[2]+r*M)
    pairs=[(p[0]*p[1],c12),(p[0]*p[2],c13),(p[1]*p[2],c23)]
    mx=imax(imax(pairs[0][0]*c12,pairs[1][0]*c13),pairs[2][0]*c23)
    big=sum((q*c*c for q,c in pairs),I(0.))+2*(e*mx)+pairs[0][0]*e*e
    G12=p[0]*h(X[0],th)+p[1]*h(X[1],th)+p[2]*h(c3,ta)
    G23=p[0]*h(X[0],ta)+p[1]*h(X[1],th)+p[2]*h(X[2],th)
    G13=p[0]*h(X[0],th)+p[1]*h(X[1],ta)+p[2]*h(X[2],th)
    W=big+M*imax(imax(G12,G23),G13)+2*(M*M*th*th)+up(4/3)*(M*M*(X[0]+th)*(X[0]+th))
    Eb=up(W.h/dn(64*np.pi)*slack)
    small=mu.h<=.2                      # done by hand in 8.3
    return dead|small|(Eb<LS)|(E.l>Eb)
def certP(B,slack):
    ph,x,E,mu,r,Xh,R,LS,dead=prep(B); cR=dn(np.cos(R)); t2=up(np.tan(R)**2)
    L=[I(dn(p.l*cR),up(p.h/cR)) for p in ph]; y=[K*x[i]*cosI(.5*L[i]) for i in range(3)]; ylow=[(x[i]*cosI(.5*L[i])).l for i in range(3)]
    y=[I(np.maximum(ylow[i],0),y[i].h) for i in range(3)]
    rhs=up(up(6*s0)*up(up(r.h*mu.h)+up(t2*Xh))*slack)
    ok=np.ones(len(B),bool); t=I(B[:,8],B[:,9])
    tot=PIi-L[0]-L[1]-L[2]; tot=I(np.maximum(tot.l,0),np.maximum(tot.h,0))   # total Lambda of small pivots
    for Z,A,C in((0,1,2),(1,0,2),(2,0,1)):    # t=0..1 covers A<->C symmetrically
        a=.5*(L[Z]+L[A])+t*tot; b=.5*(L[Z]+L[C])+(1-t)*tot   # b = C-a >= true b  (gamma_AB dropped into b)
        lhs=y[Z]+y[A]*cosI(a)+y[C]*cosI(b); ok&=lhs.l>rhs
    return dead|ok
def main():
    which=sys.argv[1]; sl=float(sys.argv[2]) if len(sys.argv)>2 else 1.
    box=[0,1.0472,0,1.0472,0,1.0472,0,.1132]+([0,1] if which=="P" else []); d=len(box)//2
    lst=[(np.array([box],float),0)]; tot=0; cert=certP if which=="P" else certI; dep=0
    while lst:
        B,dep_=lst.pop(); dep=max(dep,dep_); tot+=len(B); B=B[~cert(B,sl)]
        if not len(B): continue
        if dep_>75: print("STUCK",len(B),B[0]); sys.exit(1)
        wd=(B[:,1::2]-B[:,::2])*np.array(([1,1,1,4] if which=="I" else [1,1,1,4,.5])); k=wd.argmax(1); i=np.arange(len(B))
        c=(B[i,2*k]+B[i,2*k+1])/2; B1=B.copy(); B2=B.copy(); B1[i,2*k+1]=c; B2[i,2*k]=c
        N=np.concatenate([B1,B2])
        for q in range(0,len(N),100000): lst.append((N[q:q+100000],dep_+1))
        if tot>6e7: print("too many boxes",tot); sys.exit(2)
    print(which,"slack",sl,"VERIFIED; boxes",tot,"depth",dep)
main()
