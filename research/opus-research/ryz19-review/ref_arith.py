"""Exact check of Theorem 2 / Lemma 2, own code: integer three-term recurrence.
x Z_l = ((l+n-2) Z_{l+1} + l Z_{l-1})/(2l+n-2), h^2 = 3/(n+2).  Write Z_l(h) = h^(l mod 2) * w_l, w_l rational."""
from fractions import Fraction as Fr
import sys
LM=int(sys.argv[1]) if len(sys.argv)>1 else 600
def zeros(n,LM):
    h2=Fr(3,n+2); w=[Fr(1),Fr(1)]; z=[]
    for l in range(1,LM):
        hw=w[l]*(h2 if l%2==1 else 1)      # h*Z_l = h^{(l+1) mod 2} * hw
        w.append(((2*l+n-2)*hw-l*w[l-1])/(l+n-2))
        if w[-1]==0: z.append(l+1)
    return z
for n in range(3,41):
    cls = n%3==0 or n%9 in(5,8)
    c2=Fr(4-n,n+2)
    niv = c2 in (0,Fr(1,2),Fr(-1,2),1,-1)
    z=zeros(n,LM if cls else 200)
    print(n,'CLAIMED' if cls else '-', 'cos2a=',c2,'a/pi rational' if niv else 'a/pi irrational','zeros:',z[:6],'...' if len(z)>6 else '',flush=True)
    if cls: assert z==[3] and not niv
# mod-9 identity of Lemma 2(ii)
for D in range(1,200,3):
    v=91*D*D-34*D-24; assert (v%9==0)==(D%9==4)
print('all claimed n<=40 have the single zero l=3 for l<=',LM)
