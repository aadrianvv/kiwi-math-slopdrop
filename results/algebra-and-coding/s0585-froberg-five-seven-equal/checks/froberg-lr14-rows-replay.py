from math import comb
def elems(t,cut=0):
    return [x+(y<<7)+(z<<14) for x in range(t+1) for y in range(t+1-x) for z in range(t+1-x-y) if max(x,y,z,t-x-y-z)>=cut]
def rank(M):
    H={}
    for v in sorted(M,key=int.bit_count):
        while v:
            j=v.bit_length()-1
            if j not in H:
                H[j]=v
                break
            v^=H[j]
    return len(H)
def groups(t,w,m,cut=0):
    L=[[]for i in range(m)]
    for e in elems(t,cut):
        x=e%128;y=(e>>7)%128;z=e>>14
        L[(x+y*w[1]+z*w[2])%m].append(e)
    return L
def forms(t,w,r,c,m,e,shift,seed):
    D=groups(t,w,m,e)
    pure={t,t<<7,t<<14,0}
    F=[]
    for y in r:
        L=[]
        for x in c:
            P=[]
            for u in D[(x-y+shift)%m]:
                seed=(1664525*seed+1013904223)%(1<<32)
                if u in pure or seed<3*(1<<30):P.append(u)
            L.append(P)
        F.append(L)
    return F
def pencil(I,O,r,c,m,g,s,F,ord):
    pair=r if ord else [2*r[0],sum(r),2*r[1]]
    R=[dict.fromkeys(O[(g-u)%m],0) for u in pair]
    h=0
    for j,y in enumerate([0] if ord else r):
        for a,x in enumerate(c):
            for v in I[(s-x-y)%m]:
                for i in range(2):
                    for b in F[i][a]:
                        R[i+j][b+v] ^= 1<<h
                h+=1
    return [x for d in R for x in d.values()],h
def run(D,j,k,a,b,m,h=0,ord=False,seed=63841,e=None,verb=True):
    if e is None:e=D//2
    w=[1,a,b,0];r=[0,D];c=[t*D%m for t in [0,1,2,a,a+1,b,b+1]]
    F=forms(D,w,r,c,m,e,0,seed)
    delta=0 if ord else D
    V=forms(D-(j-k),w,r,c,m,e,h,seed)
    X=groups(j+delta,w,m);Y=groups(j+delta+D,w,m)
    x=groups(k+delta,w,m);y=groups(k+delta+D,w,m)
    T=n=0
    for g in range(m):
        s=(g-h)%m
        Z,z=pencil(X,Y,r,c,m,s,s,F,ord)
        if k!=j:
            U,u=pencil(X,y,r,c,m,g,s,V,ord)
            W,t=pencil(x,y,r,c,m,g,g,F,ord)
            assert u==z
            if ord:
                Z=[v<<t for v in Z]+[(v<<t)|w0 for v,w0 in zip(U,W)]
            else:
                Z=Z+[v|(w0<<z) for v,w0 in zip(U,W)]
            z+=t
        a0=rank(Z)
        want=z if ord else len(Z)
        if a0!=want:
            if verb: print('fail',D,j,k,a,b,m,h,ord,g,a0,want,flush=True)
            return None
        T+=a0;n+=z
    return T,n

for D,j,k,a,b,m,h,ord,want in [
 (14,24,24,8,19,29,9,True, (20475,20475)),
 (14,25,23,8,19,29,9,True, (41132,41132)),
 (14,7,6,3,8,17,2,False, (48618,53130)),
 (14,8,5,3,8,17,2,False, (48837,53760)),
 (8,3,3,3,7,11,0,False, (4620,5096)),
 (8,4,2,3,8,17,2,False, (9303,10374))]:
 ans=run(D,j,k,a,b,m,h,ord)
 print(D,j,k,ord,ans,flush=True)
 assert ans==want
from math import comb
def f(t):return comb(t+4,4) if t>=0 else 0
def c(e,t):return sum((-1)**i*comb(4,i)*f(t-i*e) for i in range(5))
def h(d,t):return f(t)-7*f(t-d)+21*f(t-2*d)
def abc(e,d,t):
 N=e**4
 return (N-h(d,t),h(d,t)-N-4*c(e,t-e)+7*c(e,t-d),4*c(e,4*e-5-e)-7*c(e,4*e-5-d))

def T(d):return next(t for t in range(2*d,3*d+1) if h(d,t)<=0)

for r in range(14):
 m=[10**6]*4
 alt=[]
 for q in range(11,16):
  D=14*q;d=D+r;t=T(d)
  v=[]
  for j in range(1,r+1):
   b=D+j;p=(b-1)//8
   w=2*(t-1-3*(r-j)-2*b)
   if w<17*q+4*j-6:
    assert 8*p>=D and w>=10*p+4*(b-8*p)-6
    alt.append((q,j,p))
    lo=10*p+4*(b-8*p)-6
   else:
    lo=17*q+4*j-6
   v.append(w-lo)
  m=list(map(min,m,[77*q-5-2*(t-2*r),26*q-2-t+d,2*(t-1-3*r)-74*q+5,min(v,default=999)]))
 assert min(m)>=0
 print('r',r,m,alt)

