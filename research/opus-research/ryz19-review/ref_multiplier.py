"""Step 4: derivative of A(.,h) at the unit ball in direction Z_l equals
 |S^{n-3}|-free constant  (1-h^2)^{(n-3)/2} * int_0^pi sin^{n-3} * Z_l(h) * Z_l(cos th).   (own derivation)"""
import numpy as np
from ref_section import *
from scipy.integrate import quad
for n in (3,4,5):
    for h in (np.sqrt(3/(n+2)),0.37):
        th=np.linspace(0.05,3.1,23); LM=12
        c=np.zeros(LM+1); c[0]=1
        A,J=section(c,th,h,n,jac=True)
        K=(1-h*h)**((n-3)/2)*quad(lambda a:np.sin(a)**(n-3),0,np.pi)[0]
        pred=K*Zall(LM,np.array(h),n)[None,:]*Zall(LM,np.cos(th),n).T
        fd=[]
        for l in range(1,8):
            e=1e-4; cp=c.copy(); cp[l]+=e; cm=c.copy(); cm[l]-=e
            fd.append(np.max(abs((section(cp,th,h,n)-section(cm,th,h,n))/(2*e)-pred[:,l])))
        print(f'n={n} h={h:.6f} max|J-pred|={np.max(abs(J-pred)):.1e}  finite-difference check l=1..7 max {max(fd):.1e}  Z_3(h)={Zall(3,np.array(h),n)[3]:.1e}')
