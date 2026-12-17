# Equal-degree Fröberg, five variables and seven forms: extra replay

C, twin residue multipliers, and ordinary/symmetric four-variable additional checks. Existing H=8,14 row tests in froberg-lr14-rows-replay.md and C at e₀=7 in froberg-lr14-replay.md are still needed. Binary except for the two H=5 symmetric tests over F₂₅₁ using NumPy int32; the delayed reduction subtracts terms ≤250² at most 2223 times per entry before reduction, so every intermediate fits. Run this standalone block under Python 3.10+ with assertions enabled. See froberg-equal-full.md.

```python
from itertools import product
from collections import Counter
def rank(rows):
    piv={}
    for x in sorted(rows,key=int.bit_count):
        while x:
            i=x.bit_length()-1
            if i not in piv:
                piv[i]=x;break
            x^=piv[i]
    return len(piv)
def Ctest(e,j,k,w=(1,2,3,4),c=range(7),seed=63841,h=0):
    B={t:[[] for _ in range(e)] for t in (e,e+k-j,j,k,e+j,e+k)}
    for y in product(range(e),repeat=4):
        g=sum(a*b for a,b in zip(y,w))%e
        for t in B:
            if sum(y)<=t:B[t][g].append(y)
    def form(v,h):
        F=[];s=seed
        for i in range(4):
            R=[]
            for j in c:
                L=[]
                for y in B[v][(j+h)%e]:
                    s=(1664525*s+1013904223)%(1<<32)
                    if s>=(1<<31):L.append(y)
                R.append(L)
            F.append(R)
        return F
    def M(j,k,a,F,h=0):
        D={x:i for i,x in enumerate(B[k][a])}
        off=len(D)
        H=[]
        for l,u in enumerate(c):
            for x in B[j][(a-h-u)%e]:
                v=0
                for i in range(4):
                    for y in F[i][l]:
                        z=tuple((a0+b)%e for a0,b in zip(x,y))
                        v ^= 1<<(i*off+D[z])
                H.append(v)
        return H

    F=form(e,0);V=form(e+k-j,h)
    P=0
    for a in range(e):
        Q=M(k,k+e,a,F)
        if k==j:Y=Q
        else:
            W=M(j,j+e,(a-h)%e,F)
            U=M(j,k+e,a,V,h)
            Y=Q+[x|(y<<(4*len(B[k+e][a]))) for x,y in zip(U,W)]
        r=rank(Y)
        if r!=len(Y):return 'fail',a,len(Y),r
        P+=len(Y)
    return P

from itertools import product
def twin(q,r,h,seed=63841):
 def M(t):return [x for x in product(range(q),repeat=5)if sum(x)==t]
 I=M(r);O={x:i for i,x in enumerate(M(r+h*q))}
 L=M(h*q);R=[]
 for _ in range(2):
  V=[]
  for x in L:
   seed=(1664525*seed+1013904223)%(1<<32)
   if seed>=1<<31:V.append(x)
  for x in I:
   y=0
   for z in V:
    w=tuple(a+b for a,b in zip(x,z))
    if w in O:y ^= 1<<O[w]
   R.append(y)
 return rank(R),len(R),len(O)

for e,j,k,r in [(5,8,7,4375),(5,9,6,4375),(6,10,9,9072),(6,11,8,9072),(8,14,14,15540),(8,15,13,31024)]:
 assert Ctest(e,j,k)==r
 print('C',e,j,k,r,flush=True)
for q,r,h0,ans in [(3,0,3,(2,2,5)),(5,2,3,(30,30,35)),(5,1,2,(10,10,365))]:
 assert twin(q,r,h0)==ans
 print('residue',q,r,h0,ans,flush=True)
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
def run(D,j,k,a,b,m,h=0,ord=False,seed=63841,e=None,verb=True,exact=True):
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
        if exact and a0!=want:
            if verb: print('fail',D,j,k,a,b,m,h,ord,g,a0,want,flush=True)
            return None
        T+=a0;n+=z
    return T,n

tests=[
(5, 7, 7, 4, 2, 7, 1, 1, 63841, 3, (840, 840)) ,
(5, 8, 6, 3, 7, 11, 0, 1, 63841, 3, (1743, 1743)) ,
(6, 9, 9, 3, 8, 17, 2, 1, 63841, 3, (1540, 1540)) ,
(6, 10, 8, 3, 8, 17, 2, 1, 63841, 3, (3157, 3157)) ,
(8, 13, 13, 3, 8, 17, 2, 1, 63841, 4, (3920, 3920)) ,
(8, 14, 12, 3, 8, 17, 2, 1, 63841, 4, (7945, 7945)) ,
(10, 17, 17, 3, 8, 17, 2, 1, 63841, 5, (7980, 7980)) ,
(10, 18, 16, 3, 8, 17, 2, 1, 63841, 5, (16093, 16093)) ,
(9, 4, 3, 3, 7, 11, 0, 0, 63841, 5, (12972, 14210)) ,
(9, 5, 2, 3, 8, 17, 2, 0, 63841, 5, (13113, 14616)) ,
(11, 5, 5, 3, 8, 17, 2, 0, 63841, 6, (12180, 13566)) ,
(11, 6, 4, 3, 8, 17, 2, 0, 63841, 6, (24447, 27384)) ,
]
for H,j,k,a,b,m,h0,o,s,e,z in tests:
 assert run(H,j,k,a,b,m,h0,o,s,e)==z
 print('row',H,j,k,o,z,flush=True)
for H,k,a,b,m,r,v in [
 (8,2,3,7,11,3794,196),
 (9,3,3,7,11,5950,122),
 (9,2,3,7,11,4886,427),
 (11,4,3,8,17,10689,273),
 (14,6,3,8,17,23030,280),
 (14,5,3,8,17,20384,1036)]:
 rr,n=run(H,k,k,a,b,m,0,False,63841,(H+1)//2,False,False)
 assert rr==r and 3*comb(k+2*H+3,3)-rr==v
 print('row defect',H,k,r,v,flush=True)
import numpy as np
def rankp(A,p):
 r=0;m,n=A.shape
 for j in range(n):
  c=np.flatnonzero(A[r:,j]%p)
  if len(c)==0:continue
  z=r+c[0]
  if z>r:A[[z,r],j:]=A[[r,z],j:]
  A[r,j:]=A[r,j:]%p*pow(int(A[r,j])%p,-1,p)%p
  # elimination of all at once modulo p delayed
  A[r+1:,j:]-=(A[r+1:,j:j+1]%p)*A[r,j:]
  r+=1
  if r==m:break
 return r
def sym5(j,k,e,p=251,seed=63841):
 def forms(d,seed):
  L=np.array(elems(d,e))
  F=[]
  for _ in range(2):
   F.append([])
   for _ in range(7):
    C=[]
    for v in L:
     seed=(1664525*seed+1013904223)%(1<<32)
     C.append(seed%p)
    F[-1].append((L,C))
  return F
 def make(I,J,F):
  X=elems(I+5);Y=elems(J+10)
  R={v:i for i,v in enumerate(Y)}
  M=np.zeros((3*len(Y),14*len(X)),dtype='int32')
  for l in range(2):
   for i in range(7):
    E,C=F[l][i]
    for z,x in enumerate(X):
     D=np.array([R[b+x]for b in E])
     for h in range(2):
      M[(l+h)*len(Y)+D,(i+7*h)*len(X)+z]=C
  return M
 F=forms(5,seed)
 A=make(j,j,F)
 if j!=k:
  B=make(k,k,F);C=make(j,k,forms(5-j+k,seed))
  A=np.block([[A,np.zeros((len(A),B.shape[1]),dtype='int32')],[C,B]])
 return rankp(A,p),A.shape

assert sym5(1,1,3)==(1092,(1092,1176))
assert sym5(2,0,3)==(2223,(2223,2464))
print('C, twins, and rows OK')
```
