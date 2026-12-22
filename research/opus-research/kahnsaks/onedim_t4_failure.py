# all 4 laws uniform on {2..5}: maximise sum H(Y_j), Y_j=theta_{5-j}(X_(j)); by symmetry of laws, symmetric couplings on multisets suffice.
import itertools,numpy as np
from collections import Counter
from math import log
t=4
ms=list(itertools.combinations_with_replacement(range(2,6),4))
A=np.zeros((4,t,len(ms)));C=np.zeros((4,len(ms)))
for k,m in enumerate(ms):
    for j in range(1,5):
        x=m[j-1];y=x-(x>5-j);A[j-1,y-1,k]=1
    for v in m:C[v-2,k]+=.25
from scipy.optimize import linprog
p=linprog(np.zeros(len(ms)),A_eq=C,b_eq=[.25]*4).x
p=np.zeros(len(ms))
for w in itertools.product(range(2,6),repeat=4):p[ms.index(tuple(sorted(w)))]+=1/256
need=4*log(4)-4*log(5/4)
H=lambda p:sum(-(q*np.log(np.maximum(q,1e-300))).sum() for q in (A@p))
best=9
for it in range(20000):
    q=np.maximum(A@p,1e-12);g=np.einsum('jy,jyk->k',-np.log(q),A)
    r=linprog(-g,A_eq=C,b_eq=[.25]*4); 
    # dual bound: for any q>0 prob, sum H(Y_j)<=max_p' sum_j E[-log q_j(Y_j)]
    ub=-r.fun; best=min(best,ub)
    d=r.x-p
    lo,hi=0.,1.
    for _ in range(40):
        a=lo+(hi-lo)/3;b=hi-(hi-lo)/3
        if H(p+a*d)<H(p+b*d):lo=a
        else:hi=b
    p=p+lo*d
    if best-H(p)<2e-4 or it>3000:break
print("need",need,"primal",H(p),"dual upper bound",best,"slack bound",best-need)
