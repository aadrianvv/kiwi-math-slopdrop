# least squares: odd f on S^2 in a symmetry class, Q[f]=1/2(Lap+2)|grad f|^2+det(Hess f+f)=c
# use great-circle form? use spectral: f homogeneous deg-1 ext derivatives via real spherical harmonics on grid
import numpy as np, sys
from scipy.special import sph_harm_y, lpmv, gammaln
from scipy.optimize import least_squares
pi=np.pi
def basis(modes,th,ph):
    # returns f, f_t, f_tt, f_ttt?  use formula Q with derivatives up to 3 via recursion: compute Lap f = -l(l+1) f so need grads only up to 2
    out=[]
    x=np.cos(th); s=np.sin(th)
    for (l,m,cs) in modes:
        def P(l_,m_):
            if m_>l_ or l_<0: return 0*x
            N=np.exp(.5*(np.log(2*l_+1)-np.log(4*pi)+gammaln(l_-m_+1)-gammaln(l_+m_+1)))
            return N*lpmv(m_,l_,x)
        Y=P(l,m)
        # derivative dP/dtheta = m cot P + sqrt((l-m)(l+m+1)) P^{m+1} (with CS phase sign +)
        def dY(l_,m_): return m_*x/s*P(l_,m_)+np.sqrt((l_-m_)*(l_+m_+1))*P(l_,m_+1)
        Yt=dY(l,m)
        Ytt=-x/s*Yt+(m*m/s**2-l*(l+1))*Y
        c,sn=(np.cos(m*ph),-np.sin(m*ph)) if cs=='c' else (np.sin(m*ph),np.cos(m*ph))
        g=np.sqrt(2) if m else 1
        f=g*Y*c; ft=g*Yt*c; fp=g*m*Y*sn/s
        ftt=g*Ytt*c
        ftp=g*m*sn*(Yt/s-x/s**2*Y)         # Hess(e_t,e_p)
        fpp=-l*(l+1)*f-ftt
        out.append([f,ft,fp,ftt,ftp,fpp,-l*(l+1)*ft,-l*(l+1)*fp,-l*(l+1)*f])
    return np.array(out) # modes x 9 x pts
def Q(c,B):
    f,ft,fp,a,b,d,Lt,Lp,L=np.tensordot(c,B,1)
    # 1/2 Lap|grad|^2 = |Hess|^2 + grad.grad Lap + |grad|^2
    g2=ft**2+fp**2
    return a*a+2*b*b+d*d+ft*Lt+fp*Lp+2*g2+(a+f)*(d+f)-b*b
def solve(modes,mult,Lmax,seeds=6,rng=np.random.default_rng(0),decay=2.5):
    n=int(1.3*Lmax)+6
    x,w=np.polynomial.legendre.leggauss(n*2); x=x[:n];w=w[:n]; th=np.arccos(-x)
    nph=max(8,int(3*Lmax/mult)+6)
    ph=(np.arange(nph)+.5)*2*pi/mult/nph
    T,PH=np.meshgrid(th,ph,indexing='ij'); W=np.sqrt(np.outer(w,np.ones(nph)/nph)).ravel()
    B=basis(modes,T.ravel(),PH.ravel()); ls=np.array([m[0] for m in modes],float)
    sc=ls**-decay
    best=None
    for k in range(seeds):
        c0=rng.normal(size=len(modes))*sc
        # normalise: c = mean = sum c^2 (1+l(l+1)/2)/(4pi)
        def F(u):
            c=u*sc; q=Q(c,B); C=(c**2*(1+ls*(ls+1)/2)).sum()/4/pi
            return np.append((q/C-1)*W,1e-3*(C-1))
        r=least_squares(F,c0/sc/np.sqrt((c0**2*(1+ls*(ls+1)/2)).sum()/4/pi),max_nfev=400,x_scale='jac')
        v=np.sqrt((r.fun[:-1]**2).sum())
        if best is None or v<best[0]: best=(v,r.x*sc)
        print("   seed",k,"rms",round(v,5),flush=True)
    return best,B,T,PH
if __name__=="__main__":
    typ=sys.argv[1]
    for L in map(int,sys.argv[2].split(',')):
        if typ[0]=='D': # m multiples of k, cos only ; odd l
            k=int(typ[1:]); modes=[(l,m,'c') for l in range(1,L+1,2) for m in range(0,l+1,k)]
            mult=k
            if k==0: pass
        if typ=='ax': modes=[(l,0,'c') for l in range(1,L+1,2)]; mult=1
        if typ[0]=='H': # D_kh : also z->-z even => l+m even, l odd => m odd multiples of k odd ; 
            k=int(typ[1:]); modes=[(l,m,'c') for l in range(1,L+1,2) for m in range(0,l+1,k) if (l+m)%2==0]; mult=k
        if typ[0]=='S': # D_kd-like: tetragonal (k=2): z odd & m=k odd multiples 's' , l odd : f(-z)=-? 
            k=int(typ[1:]); modes=[(l,m,'c') for l in range(1,L+1,2) for m in range(k,l+1,2*k)]; mult=k
        b,B,T,PH=solve(modes,mult,L,seeds=int(sys.argv[3]))
        f=np.tensordot(b[1],B[:,0],1)
        print(typ,L,len(modes),"best rms",b[0],"max f",abs(f).max(),flush=True)
        print("   ",[(m[:2],round(x,3)) for m,x in zip(modes,b[1])][:12])
