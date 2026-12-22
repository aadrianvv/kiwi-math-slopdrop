"""Floating-point sanity check of Lemma 4 (linear relation), Lemma 5 (one sign) and Lemma 6 (inclusion) of PROOF.md.
Test body: K = intersection of two balls of different radii (not centrally symmetric). For an open set of directions the
plane cutting both balls in congruent discs gives a symmetric, non-diametral section, so the local lemmas can be tested."""
import numpy as np
rng=np.random.default_rng(1)
o1=np.array([.1,.0,.5]); o2=-o1; k1,k2=1.3**2,1.2**2       # centres o1,o2; squared radii k1,k2
t=lambda x:(k1-k2)/(2*(o2-o1)@x)                            # equal discs: k1-(t-o1x)^2 = k2-(t-o2x)^2
def disc(x):                                               # centres of the two discs and common radius
    s=t(x); g1=o1+(s-o1@x)*x; g2=o2+(s-o2@x)*x
    r1=k1-(s-o1@x)**2; r2=k2-(s-o2@x)**2; assert abs(r1-r2)<1e-12 and r1>0
    return g1,g2,np.sqrt(r1)
cen=lambda x:sum(disc(x)[:2])/2                            # centre of the lens-shaped section
def rad(p,dirs):                                           # radial function of K from p along rows of dirs
    out=[]
    for o,k in((o1,k1),(o2,k2)):
        b=dirs@(p-o); a=(dirs**2).sum(1); out.append((-b+np.sqrt(b*b-a*((p-o)@(p-o)-k)))/a)
    return np.minimum(*out)
worst=0
for trial in range(6):
    while True:
        x=rng.normal(size=3); x/=np.linalg.norm(x)
        try: g1,g2,R=disc(x)
        except AssertionError: continue
        if .1<np.linalg.norm(g1-g2)<1.8*R: break
    c=cen(x); u=np.linalg.svd(x[None])[2][1:]              # u: orthonormal basis of xi^perp
    th=np.linspace(0,2*np.pi,2001)[:-1]+.0007; w=np.c_[np.cos(th),np.sin(th)]
    r=rad(c,w@u); w=w*r[:,None]; X=c+w@u
    assert abs(r-np.roll(r,1000)).max()<1e-12              # the section is symmetric about c
    on1=abs(((X-o1)**2).sum(1)-k1)<1e-9; N=np.where(on1[:,None],X-o1,X-o2)
    h=N@u.T; l=np.linalg.norm(h,axis=1); nu=h/l[:,None]; q=(N@x)/l; q2=np.roll(q,1000); qe=(q+q2)/2; qo=(q-q2)/2
    # derivatives along the two chart directions v (xi ~ xi0+v, plane z=tau-v.y with origin at c)
    e=1e-5; E=[]
    for v in np.eye(2):
        f=lambda s:(lambda y:(y/np.linalg.norm(y)))(x+s*v@u)
        tau=lambda s:(t(f(s))-c@f(s))/(f(s)@x)
        gam=(cen(f(e))-cen(f(-e)))@u.T/(2*e); ta=(tau(e)-tau(-e))/(2*e)
        res=nu@gam+qo*ta-qe*(w@v); worst=max(worst,abs(res).max()); E.append(ta)
    # inclusion: widths of parallel sections on the side given by the sign of q_e
    s=np.sign(qe.mean()); assert (s*qe).min()>-1e-9
    for ds in(.02,.1,.2):
        for sgn in(1,-1):
            p=c+sgn*ds*x; rr=rad(p,(np.c_[np.cos(th),np.sin(th)])@u)
            if not np.isfinite(rr).all() or rr.min()<=0: continue
            Y=np.c_[np.cos(th),np.sin(th)]*rr[:,None]; hs=(Y@nu.T).max(0); wid=hs+np.roll(hs,1000)
            ok=(wid<=2*(w*nu).sum(1)+1e-6).all()
            if sgn==s: assert ok
            elif ds==.02: other=ok
    print(f"trial {trial}: |t'|={np.hypot(*E):.3f}  q_e in [{qe.min():.4f},{qe.max():.4f}]  inclusion on predicted side: True, other side: {other}")
print("max residual of the linear relation:",f"{worst:.1e}")
