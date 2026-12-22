# High-precision independent check of the Section 3 and Section 5 inequalities, incl. nearly degenerate configurations (60 digits)
from mpmath import mp, mpf, sin, cos, tan, pi
import random
mp.dps=60; random.seed(3)
def cfg():
    # exponents spread over many scales
    w=[mpf(random.random())*mpf(10)**(-random.choice([0,0,0,1,3,6])) for _ in range(4)]; t=sum(w); return [v/t*pi/2 for v in w[:3]]
m=[mpf('-inf')]*3; mr=mpf('inf')
for _ in range(60000):
    x,a,y=cfg(); q=[mpf(0),2*x,2*x+2*a,2*(x+a+y)]
    # mu from scratch: kernel of (1,cos,sin) at 4 points, normalised by barycentric products
    d=lambda i,j:sin((q[j]-q[i])/2)
    mu=[d(1,2)*d(2,3)*d(1,3),-d(0,2)*d(2,3)*d(0,3),d(0,1)*d(1,3)*d(0,3),-d(0,1)*d(1,2)*d(0,2)]
    sc=max(abs(u) for u in mu); assert abs(sum(mu))<mpf(10)**-50 and abs(sum(u*cos(t) for u,t in zip(mu,q)))<mpf(10)**-50 and abs(sum(u*sin(t) for u,t in zip(mu,q)))<mpf(10)**-50
    S=sum(sin(q[j]-q[i])*mu[i]*mu[j] for i in range(4) for j in range(i+1,4))
    lam=2*sin(a)/((tan(x)+tan(y))*cos(a)+2*sin(a))          # Lemma 2 bound, own derivation
    m[0]=max(m[0],lam*(tan(x)*(mu[0]**2+mu[1]**2)+tan(y)*(mu[2]**2+mu[3]**2))/-S)
    t=min(tan(x),tan(y)); ls=t/(t+tan(a))                     # Lemma 3
    for n,l in ((1,mpf(0)),(2,ls)):
        m[n]=max(m[n],((1-l)*(tan(x)*mu[0]**2+tan(y)*mu[3]**2)+l*tan(a)*(mu[1]**2+mu[2]**2))/-S)
    r=[mpf(10)**random.uniform(-4,4) for _ in range(3)]
    mr=min(mr,1-sum(1/(1+r[i]+1/r[(i+1)%3]) for i in range(3)))
print("max of (kappa part)/|S|: Lemma2, Lemma3 lam=0, Lemma3 lam=lam*: 1 -",[mp.nstr(1-v,5) for v in m]); print("hexagon: min 1-sum =",mp.nstr(mr,5))
