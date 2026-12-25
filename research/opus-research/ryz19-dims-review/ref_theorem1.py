"""Floating-point spot checks (not proof) of the L-dependent and n-dependent steps of Theorem 1 of ryz19, for resonances with L>3.
(a) Lemma 7: [D^2 G(1)[Z_L, Z_m]]_L = -h Z_L'(h) for m=0, 0 for even m>2L (and usually not 0 for 0<m<=2L);
(b) Prop. 1: k^2 * column sums of E^{-1}R / eps bounded in k and as eps->0 (uses the 2nd referee's p1.py, new (n,L));
(c) Lemma 10/(R2): the first divisors |d*_l| and their size for l != L."""
import sys,os,numpy as np
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','ryz19-review2')); sys.dont_write_bytecode=True
import p1
from ref_body import Z,refine,quad,section,LD
for n,L in ((5,5),(7,7),(8,5),(10,5),(16,11)):
    x=refine(n,L); hs=x[x>1e-9]
    for h in (hs[0],hs[-1]):
        N=80; g=refine(n,N); zz=Z(n,N+1,g); gw=(1-g*g)/zz[N-1]**2; gw/=gw.sum(); t,w=quad(n,70)
        PL=zz[L]*gw/((zz[L]**2)@gw); e=LD(1e-4); out=[]
        for m in [0,2,2*L-2,2*L,2*L+2,2*L+4,2*L+6]:
            Jp=section(n,h,g,np.zeros(1,LD),[m],t,w,e,L)[1][:,0]; Jm=section(n,h,g,np.zeros(1,LD),[m],t,w,-e,L)[1][:,0]
            out.append((m,round(float(PL@(Jp-Jm)/(2*e)*(1-h*h)/(n-1)),7)))
        z=Z(n,L+1,np.array([h])); dZ=float(LD(L)*(L+n-2)/LD(2*L+n-2)*(z[L-1]-z[L+1])[0]/(1-h*h))
        print(f"(a) n={n} L={L} h={float(h):.5f}: -hZ_L'(h)={-float(h)*dZ:.7f}; mixed coefficients by mode",out,flush=True)
        P=p1.setup(n,float(h),300); ds=abs(P['ds']); o=np.argsort(np.where(np.arange(300)==L,9,ds))[:3]
        print(f"(c)   d*_L={P['ds'][L]:.1e}; three smallest |d*_l|, l!=L, l<300:",[(int(i),round(float(ds[i]),5)) for i in o])
        rng=np.random.default_rng(3); dx=rng.normal(size=5); dy=np.r_[0,rng.normal(size=4)]
        for eps in (.004,.002,.001):
            gx=np.zeros(5); gx[1]=1; gy=np.zeros(5); gy[1]=1
            kap,D,R,Rt=p1.Rem(gx+eps*.2*dx,gy+eps*.2*dy,P); col=abs(Rt)[:270,:].sum(0)*P['k']**2/eps
            print("(b)   eps",eps,"k^2|col|/eps, windows of l:",[round(float(col[i:j].max()),3) for i,j in [(0,5),(5,20),(20,60),(60,120),(120,240)]],flush=True)
