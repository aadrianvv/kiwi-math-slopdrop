"""Check  Q(f) = -b(N+1) ∫ [ (Lap f)^2/(N+2) - S(df,df) + f^2|S|^2 ]  (b=1/(N+2), H_aff=0)
against direct differentiation of  J(r)=∫ y^{(k-1)(1-b)} r^{al} (-r')^{b(k-1)} (-r'')^b dy
for SO(k)xSO(n-k)-invariant hypersurfaces |z|=r(|y|).  Both quadratic forms are brought to
A chi''^2 + B chi'^2 + C chi^2 modulo total derivatives and A,B,C are compared at random jets
of r satisfying the Euler equation.  60-digit arithmetic; exploratory check, not a proof."""
import mpmath as mp, random
mp.mp.dps=60; O=9
class T:   # truncated Taylor series in (y-1)
    def __init__(s,c): s.c=(list(c)+[mp.mpf(0)]*O)[:O]
    def __add__(s,o): o=t(o); return T([a+b for a,b in zip(s.c,o.c)])
    __radd__=__add__
    def __neg__(s): return T([-a for a in s.c])
    def __sub__(s,o): return s+(-t(o))
    def __rsub__(s,o): return t(o)-s
    def __mul__(s,o):
        o=t(o); return T([mp.fsum(s.c[i]*o.c[j-i] for i in range(j+1)) for j in range(O)])
    __rmul__=__mul__
    def __pow__(s,e):
        e=mp.mpf(e); r=[s.c[0]**e]
        for m in range(1,O): r.append(mp.fsum((e*i-(m-i))*s.c[i]*r[m-i] for i in range(1,m+1))/(m*s.c[0]))
        return T(r)
    def __truediv__(s,o): return s*t(o)**-1
    def __rtruediv__(s,o): return t(o)*s**-1
    def d(s): return T([(i+1)*s.c[i+1] for i in range(O-1)])
def t(o): return o if isinstance(o,T) else T([mp.mpf(o)])
def reduce(c00,c01,c11,c02,c12,c22):
    return [c22, c11-2*c02-c12.d(), c00-c01.d()+c02.d().d()]
def compare(n,k,rng):
    N=n-1;b=mp.mpf(1)/(n+1);d=n-k-1;al=d*n*b;ga=b*(k-1);y=T([1,1])
    def E(r): return y**((k-1)*(1-b))*r**al*(-r.d())**ga*(-r.d().d())**b
    def euler(r):
        e=E(r);p=-r.d();g=-r.d().d(); P=b*e/g; M=ga*e/p
        return al*e/r+M.d()-P.d().d()
    c=[mp.mpf(rng.randint(5,20))/10,-mp.mpf(rng.randint(5,30))/10,-mp.mpf(rng.randint(5,30))/10,mp.mpf(rng.randint(-20,20))/10]
    for j in range(4,O):       # euler is affine in the newest coefficient
        def val(x):
            return euler(T(c+[x])).c[j-4]
        v0=val(mp.mpf(0));v1=val(mp.mpf(1)); c.append(-v0/(v1-v0))
    r=T(c);p=-r.d();g=-r.d().d();e=E(r)
    a0=al/r;a1=-ga/p;a2=-b/g        # d log E = a0 chi + a1 chi' + a2 chi''
    q1=reduce(e*(a0*a0-al/r**2),e*a0*a1,e*(a1*a1-ga/p**2),e*a0*a2,e*a1*a2,e*(a2*a2-b/g**2))
    mu=(g*p**(k-1)*y**(-(k-1))*r**(-d))**b
    h1=g/mu;h2=p*y/mu;h3=r/mu;w=y**(k-1)*r**d*mu
    lap=lambda f:(w/h1*f.d()).d()/w
    x1=(lap(y)-(k-1)*y/h2)/N; x2=(lap(r)-d*r/h3)/N
    S1=-x1.d();S2=-x1/y;S3=-x2/r
    tr=(S1+(k-1)*S2+d*S3).c[0]
    # f=chi/mu ; f'=m chi'+m1 chi ; Lap f = L2 chi''+L1 chi'+L0 chi
    m=1/mu;m1=m.d();u=w/h1
    L2=u*m/w;L1=(u.d()*m+2*u*m1)/w;L0=(u*m1).d()/w
    F=-b*(N+1)*w;s=S1/h1;nn=S1*S1+(k-1)*S2*S2+d*S3*S3
    q2=reduce(F*(b*L0*L0-s*m1*m1+nn*m*m),F*(b*L0*L1-s*m*m1),F*(b*L1*L1-s*m*m),F*b*L0*L2,F*b*L1*L2,F*b*L2*L2)
    return tr,[mp.fabs((A.c[0]-B.c[0])/A.c[0]) for A,B in zip(q1,q2)]
if __name__=="__main__":
    rng=random.Random(1)
    for n,k in((3,1),(4,1),(4,2),(5,2),(6,3),(9,4)):
        for _ in range(2):
            tr,e=compare(n,k,rng); print(n,k,"trS",mp.nstr(tr,3),"rel.err A,B,C",[mp.nstr(x,3) for x in e])
