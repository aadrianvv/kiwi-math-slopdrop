"""gauge q of r^2+m z^2+(1-m) z^{2p}=1 (then stretched by a in z); q,q',q'' in the latitude w by implicit differentiation."""
import numpy as np
from lin3 import Family
class Super(Family):
    def __init__(s,a,m,p): s.a,s.m,s.p=a,m,p
    def qp(s,w):
        m,p=s.m,s.p; s2=np.sin(w)**2; S2=np.sin(2*w); C2=np.cos(2*w); al=1-(1-m)*s2; be=(1-m)*s2**p
        Q=np.ones_like(w)
        for _ in range(60): Q=Q-(Q**p-al*Q**(p-1)-be)/(p*Q**(p-1)-(p-1)*al*Q**(p-2))
        a1=-(1-m)*S2; a2=-2*(1-m)*C2; b1=(1-m)*p*s2**(p-1)*S2; b2=(1-m)*p*((p-1)*s2**(p-2)*S2**2+2*s2**(p-1)*C2)
        FQ=p*Q**(p-1)-(p-1)*al*Q**(p-2); FQQ=p*(p-1)*Q**(p-2)-(p-1)*(p-2)*al*Q**(p-3)
        # G(Q,al,be)=Q^p-al Q^{p-1}-be
        Q1=(a1*Q**(p-1)+b1)/FQ
        Q2=(a2*Q**(p-1)+b2+2*a1*(p-1)*Q**(p-2)*Q1-FQQ*Q1**2)/FQ
        q=np.sqrt(Q); d=Q1/(2*q); return q,d,(Q2/2-d*d)/q
if __name__=='__main__':
    from full3 import info
    for p in(3,4,6):
        for m in (.02,.05,.1):
            print(p,m,[(a,[int(info(Super(a,m,p),4,n,max(a,6))[0]) for n in(28,40)]) for a in(4,6,8,10,13,16,20)],flush=True)
