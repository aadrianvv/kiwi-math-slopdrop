# size of H/c_n against M for admissible (lam,ze) far out, elliptic paraboloid D=0.7: test of (4.1)
from elliptic import *; import time
setp(500); eps=mpfr(2)**-500; D=mpfr('0.7')
t0=time.time()
for n in (0,4):
  for La in (25,100,400,1600):
    for C0 in (1000000,8):
      for arg in (0,2.0944):
        lam=La*cis(mpfr(arg)); ze=gmpy2.sqrt(mpfr(La)/C0)*cis(mpfr(1.0)); m=Mode(lam,ze,n,D,'c',prec=500)
        c=mpc(1)
        for j in range(n-2,-1,-2): c*=-(lam-mpc(0,1)*ze*(2*j+2))/((2*j+2)*(2*j+4))
        M=max(1,n,La**.5); v=[float(gmpy2.log(max(abs(c*m.H(*[mpfr(q) for q in P],eps)) for P in Ps)))/M for Ps in (((.3,.2,.1),(.01,.3,.5)),((1.2,.9,-1.1),(.2,1.5,1.2)))]
        print("n",n,"|lam|",La,"C0",C0,"arg %.2f"%arg,"log|H|/M: |P|~0.6: %.2f  |P|~2: %.2f"%tuple(v),"%.0fs"%(time.time()-t0),flush=True)
