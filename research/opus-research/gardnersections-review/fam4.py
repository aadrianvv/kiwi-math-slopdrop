# full mode-4 operator (n=4) along the family K_theta of PROOF.md 5.1, with the author's bump W; compare the zero with the author's 2x2 determinant
import sys; sys.path.insert(0,'/home/user/kiwi-math-slopdrop/research/opus-research/gardnersections')
from lin4 import *; import check_sign as cs; from scipy.optimize import brentq
cs.setup_g()
class KT:
    def __init__(s,a,th): s.b=cs.Body(a,th); s.a=a
    def jet(s,S,t):
        a=s.a; t=np.abs(t); eta=(a*t)**2/np.maximum(1-t*t,1e-300); pole=t>1-1e-13; z=np.where(pole,0,s.b.z_of_eta(np.where(pole,0,eta)))
        r,r1,r2=s.b.prof(z); Z=1/a**2; m=r*r+z*z*Z; m1=2*(r*r1+z*Z); m2=2*(r1*r1+r*r2+Z)
        q=m**-.5;qz=-.5*m**-1.5*m1;qzz=.75*m**-2.5*m1*m1-.5*m**-1.5*m2
        u=z/a; T=u*q; tz=q/a+u*qz; tzz=2*qz/a+u*qzz; q1=qz/tz; q2=(qzz-q1*tzz)/tz**2; ell=z>2.41
        q1=np.where(ell|pole,0,q1);q2=np.where(ell|pole,0,q2);q=np.where(ell|pole,1,q); o=0*q; return np.array([q,o,q1,o,o,q2])
if __name__=="__main__":
    for a,Js in ((12.,(80,110)),):
        for J in Js:
            L=Lin(4,J,int(3*J),4); print(a,J,["th=%g %+d %.2e %.1e"%((th,)+L.sm(KT(a,th),a)[:3]) for th in (-1.,0.,.5,1.)],flush=True)
            f=lambda th:(lambda r:r[0]*r[1])(L.sm(KT(a,th),a))
            if f(0.)*f(1.)<0: print("   zero theta =",brentq(f,0,1,xtol=1e-4),flush=True)
        D=lambda th:cs.Ddirect(4,a,th)[0]; print("   author's D: ",[D(t) for t in (-1.,0.,.5,1.)], "zero",brentq(D,0,1,xtol=1e-4) if D(0.)*D(1.)<0 else None,flush=True)
