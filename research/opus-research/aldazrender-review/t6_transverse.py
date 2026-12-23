"""Floating-point look at Prop. 4 / (3.3) for p=2: log sup_r sum_k e^{2Sk}|u_k|^2 divided by 2M, for lambda on the edge and
inside of the sector, |zeta|^2=|lambda|/8, all phases of zeta; delta2=0.7 (fold) and 0 (round).  Should stay bounded in M."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from t5_p2_line import *
for dl in (0.7,0.):
    for S in (0.,2.):
        for M in (4,8,16,24):
            w=-9
            for n in {0,1,M//2,M}:
                mm=n+18+M//2; ms=[m for m in range(-mm,mm+1) if (m-n)%2==0]
                for g in (-2*np.pi/3,0.,2*np.pi/3):
                    for a in (0,.25,.5,.75):
                        lam=M*M*np.exp(1j*g); ze=M/8**.5*np.exp(1j*np.pi*a)
                        u,_=radial(lam,ze,n,dl,ms,[],Nr=28)
                        e=np.exp(2*S*np.abs(np.array(ms)))[:,None]
                        w=max(w,np.log((e*abs(u)**2).sum(0).max())/2/M)
            print("delta2=%.1f S=%.0f M=%2d  max log(weighted norm)/M = %.3f"%(dl,S,M,w),flush=True)
