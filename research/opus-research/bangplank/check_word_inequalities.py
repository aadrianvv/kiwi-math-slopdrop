"""Sanity check (floating point, 100 digits; NOT part of the proof) for n=2 of
  (5.1)  (A.v)^2/W >= v.M v                  for the four complete words
  (6.3)  1 + sum_{complete w} 1/W_w(T) >= 1/(p1+p2)   for ANY two planks
on random triangles.  exp(-H) with H = max of three linear forms is integrated
in closed form over the polygons on which one form is active."""
import itertools, random
from mpmath import mp, mpf, exp, sqrt
mp.dps=100
R=random.Random(1)
def clip(P,a,b):                       # keep a*x+b*y>=0
    out=[]
    for k in range(len(P)):
        p,q=P[k],P[(k+1)%len(P)]; f=a*p[0]+b*p[1]; g=a*q[0]+b*q[1]
        if f>=0: out.append(p)
        if (f>0 and g<0) or (f<0 and g>0):
            t=f/(f-g); out.append((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])))
    return out
def dd(v):                             # divided difference of e^{-.}: simplex integral
    u=sorted(v)
    if u[-1]-u[0]<mpf(10)**-25:        # series around the mean
        m=sum(u)/3; e2=sum((x-m)**2 for x in u)
        return exp(-m)*(mpf(1)/2+e2/24*mpf(1)/2)
    def d1(a,b): return exp(-a) if abs(a-b)<mpf(10)**-60 else (exp(-a)-exp(-b))/(b-a)
    return (d1(u[0],u[1])-d1(u[1],u[2]))/(u[2]-u[0])
def tri(a,b,p,q,r):
    det=abs((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]))
    return det*dd([a*z[0]+b*z[1] for z in (p,q,r)])
def Wint(a,b,T):
    s=mpf(0)
    for k in range(3):
        P=[(mpf(0),mpf(0)),(T,mpf(0)),(T,T),(mpf(0),T)]
        for j in range(3):
            if j!=k and P: P=clip(P,a[k]-a[j],b[k]-b[j])
        for m in range(1,len(P)-1): s+=tri(a[k],b[k],P[0],P[m],P[m+1])
    return s
G=lambda c,T:T if c==0 else (1-exp(-c*T))/c
def run(T,V,pl):
    Y=[];p=[]
    for f,l,u in pl:
        th=[(v[0]*f[0]+v[1]*f[1]-l)/(u-l) for v in V]
        Y.append({-1:[-x for x in th],1:[x-1 for x in th]}); p.append(1/(max(th)-min(th)))
    S=mpf(0);sl=[]
    for s,t in itertools.product((-1,1),repeat=2):
        a,b=Y[0][s],Y[1][t]; W=Wint(a,b,T); S+=1/W
        d1=a[b.index(max(b))]; d2=b[a.index(max(a))]   # generic: unique maximiser
        A=(G(max(b),T),G(max(a),T))
        q11=A[0]**2/W-d1*A[0]; q22=A[1]**2/W-d2*A[1]; q12=A[0]*A[1]/W-1
        sl.append(((q11+q22)/2-sqrt(((q11-q22)/2)**2+q12**2))/(1+abs(q11)+abs(q22)))
    return min(sl),1+S-1/sum(p),sum(p)
m1=m2=mpf(10)
for k in range(1500):
    V=[(mpf(R.gauss(0,1)),mpf(R.gauss(0,1))) for _ in range(3)]
    pl=[]
    for i in range(2):
        f=(mpf(R.gauss(0,1)),mpf(R.gauss(0,1))); v=[z[0]*f[0]+z[1]*f[1] for z in V]
        lo,hi=min(v),max(v);w=hi-lo; c,e=sorted(mpf(R.uniform(-.1,1.1)) for _ in range(2))
        pl.append((f,lo+c*w,lo+max(e,c+mpf('.05'))*w))
    s,g,P=run(mpf(R.choice([1,3,8,30])),V,pl); m1=min(m1,s);m2=min(m2,g)
print("least normalised eigenvalue in (5.1), 6000 words:",mp.nstr(m1,6))
print("least slack in (6.3), 1500 plank pairs:          ",mp.nstr(m2,6))
assert m1>-mpf(10)**-60 and m2>0     # zero is attained in the limit; rounding is far below 1e-60
