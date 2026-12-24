# Equal-degree Fröberg, five variables and seven forms: direct replay

Direct binary checks in the monomial complete intersection. Tuple format (d,t,m,weights,a,b,seed,rank). The final input exponent is implicit and has weight zero. Run this standalone block under Python 3.10+ with assertions enabled. See froberg-equal-full.md.

```python
from math import comb
def f(t):return comb(t+4,4) if t>=0 else 0
def c(e,t):return sum((-1)**i*comb(4,i)*f(t-i*e) for i in range(5))
def h(d,t):return f(t)-7*f(t-d)+21*f(t-2*d)
def abc(e,d,t):
 N=e**4
 return (N-h(d,t),h(d,t)-N-4*c(e,t-e)+7*c(e,t-d),4*c(e,4*e-5-e)-7*c(e,4*e-5-d))

def T(d):return next(t for t in range(2*d,3*d+1) if h(d,t)<=0)
def slices(d,t,m,w):
 L=[[]for _ in range(m)]
 for a in range(d):
  for b in range(d):
   for c in range(d):
    q=t-a-b-c
    g=w[0]*a+w[1]*b+w[2]*c
    p=a+(b<<7)+(c<<14)
    for u in range(max(0,q-d+1),min(q+1,d)):
     L[(g+w[3]*u)%m].append(p+(u<<21))
 return L
def rank(rows):
 B={}
 for v in sorted(rows,key=int.bit_count):
  while v:
   j=v.bit_length()
   y=B.get(j)
   if not y:B[j]=v;break
   v^=y
 return len(B)
def test(d,t,m=1,w=(1,2,4,8),a=0,b=0,s=63841,verbose=0):
 K=slices(d,t-2*d,m,w)
 X=slices(d,t-d,m,w)
 Y=slices(d,t,m,w)
 H=slices(d,d,m,w)
 r=0
 F=[]
 for c0 in [a,b]:
  L=[]
  for x in H[c0%m]:
   s=(1664525*s+1013904223)%(1<<32)
   if s>=(1<<31 if d==5 else 1<<30):L.append(x)
  F.append(L)
 for g,y in enumerate(Y):
  x0=X[(g-a)%m];x1=X[(g-b)%m]
  n=len(x0)+len(x1);want=len(y) if h(d,t)<=0 else n-len(K[(g-a-b)%m])
  A=dict.fromkeys(y,0)
  j=0
  for z,L in zip([x0,x1],F):
   for u in z:
    v=1<<j
    for e in L:
     if u+e in A:A[u+e]^=v
    j+=1
  l=rank(A.values());r+=l
  if l!=want:
   if verbose:print('fail',d,t,m,w,a,b,g,len(y),n,want,l,flush=True)
   return None
 return r

checks=[
(5, 10, 1, (1, 2, 3, 4), 0, 0, 63841, 241),
(5, 11, 1, (1, 2, 3, 4), 0, 0, 63841, 365),
(6, 13, 1, (1, 2, 3, 4), 0, 0, 63841, 605),
(6, 14, 1, (1, 2, 3, 4), 0, 0, 63841, 735),
(7, 16, 1, (1, 2, 3, 4), 0, 0, 63841, 1265),
(7, 17, 1, (1, 2, 3, 4), 0, 0, 63841, 1330),
(8, 19, 1, (1, 2, 3, 4), 0, 0, 63841, 2345),
(8, 20, 1, (1, 2, 3, 4), 0, 0, 63841, 2226) ,
(9, 21, 1, (1, 2, 3, 4), 0, 0, 63841, 3255) ,
(9, 22, 1, (1, 2, 3, 4), 0, 0, 63841, 3750) ,
(10, 24, 7, (1, 6, 2, 4), 2, 1, 63841, 5350) ,
(10, 25, 7, (1, 6, 2, 4), 2, 1, 63841, 5631) ,
(11, 27, 11, (1, 10, 3, 6), 4, 2, 63841, 8304) ,
(11, 28, 11, (1, 10, 3, 6), 4, 1, 63841, 8135) ,
(12, 29, 13, (1, 10, 3, 12), 4, 7, 63841, 10584) ,
(12, 30, 13, (1, 10, 3, 12), 4, 7, 63841, 11901) ,
(13, 32, 17, (1, 15, 10, 13), 2, 1, 63841, 15400) ,
(13, 33, 17, (1, 15, 10, 13), 2, 1, 63841, 16215) ,
(14, 35, 23, (1, 18, 4, 22), 8, 2, 63841, 21670) ,
(14, 36, 23, (1, 18, 4, 22), 8, 11, 63841, 21590) ,
(15, 37, 29, (1, 18, 25, 4), 16, 25, 63841, 26270) ,
(15, 38, 29, (1, 18, 25, 4), 16, 14, 63841, 29130) ,
(16, 40, 31, (1, 29, 18, 25), 2, 18, 63841, 35505) ,
(16, 41, 31, (1, 29, 18, 25), 2, 18, 63841, 37390) ,
(17, 43, 37, (1, 34, 7, 35), 17, 29, 63841, 46945) ,
(17, 44, 37, (1, 34, 7, 35), 17, 32, 63841, 47265) ,
(18, 45, 47, (1, 34, 7, 35), 17, 8, 63841, 55065) ,
(18, 46, 47, (1, 34, 7, 35), 9, 21, 63841, 60510) ,
(19, 48, 53, (1, 34, 48, 7), 33, 37, 63841, 70829) ,
(19, 49, 53, (1, 34, 48, 7), 33, 43, 63841, 74595) ,
(20, 51, 61, (1, 57, 34, 48), 5, 7, 63841, 89705) ,
(20, 52, 61, (1, 57, 34, 48), 5, 59, 63841, 90965) ,
(21, 54, 23, (1, 18, 4, 22), 8, 22, 63841, 112070) ,
(21, 55, 71, (1, 67, 12, 68), 34, 53, 63841, 109851) ,
(22, 56, 83, (1, 67, 12, 68), 34, 8, 63841, 127610) ,
(22, 57, 83, (1, 67, 12, 68), 34, 42, 63841, 134400) ,
(23, 59, 97, (1, 67, 95, 12), 66, 6, 63841, 156600) ,
(23, 60, 97, (1, 67, 95, 12), 66, 5, 63841, 159626) ,
(24, 62, 107, (1, 67, 95, 12), 43, 81, 63841, 190200) ,
(24, 63, 79, (1, 67, 12, 68), 34, 32, 63841, 188190) ,
(25, 64, 127, (1, 112, 67, 95), 10, 27, 63841, 213160) ,
(25, 65, 127, (1, 112, 67, 95), 10, 12, 63841, 224506) ,
(26, 67, 137, (1, 133, 22, 134), 68, 105, 63841, 255354) ,
(26, 68, 137, (1, 133, 22, 134), 68, 110, 63841, 261315) ,
(27, 70, 151, (1, 133, 22, 134), 68, 119, 63841, 303435) ,
(27, 71, 151, (1, 133, 22, 134), 68, 43, 63841, 302400) ,
]
assert [(r[0],r[1])for r in checks]==[(d,t)for d in range(5,28)for t in (T(d)-1,T(d))]
for d,t,m,w,a,b,s,r in checks:
 assert t<min(3*d,6*(d//2)+2*(d%2))
 assert test(d,t,m,w,a,b,s)==r
 rows=f(t)-5*f(t-d)+10*f(t-2*d)
 assert rows-r==max(0,h(d,t))
 print(d,t,rows,r,flush=True)
print('direct ranks OK')
```
