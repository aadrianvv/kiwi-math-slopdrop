# Equal-degree Fröberg, five variables and seven forms: ab replay

Single, paired and joint A/B rank checks. Existing e₀=7 standard pairs in froberg-lr14-replay.md are still needed. Each rank is exact over the binary field; defect values bound generic defects from above. Run this standalone block under Python 3.10+ with assertions enabled. See froberg-equal-full.md.

```python
# Pure Python 3.10+. No random search or external package.
from itertools import product, permutations
from math import comb

def echelon(rows):
    piv = {}
    for x in rows:
        while x:
            j = x.bit_length() - 1
            if j not in piv:
                piv[j] = x
                break
            x ^= piv[j]
    return piv

def rank(rows):
    return len(echelon(rows))

def grade_lists(t, a, b, m, cutoff=0):
    # x1, x2, x3, x4, x5 weights 1,2,a,b,0; cutoff e restricts to I_t.
    L = [[] for i in range(m)]
    for x in range(t+1):
        for y in range(t-x+1):
            for z in range(t-x-y+1):
                u = x + (y<<7) + (z<<14)
                g = x + 2*y + a*z
                lo = cutoff if max(x,y,z)<cutoff else 0
                for w in range(lo,t-x-y-z+1):
                    L[(g+b*w)%m].append(u+(w<<21))
    return L

def cols(e,a,b,m):
    return [e*t%m for t in [1,2,4,a,2*a,b,2*b]]

def block(R,C,c,F,m,g,s):
    T = dict.fromkeys(R[g], 0)
    k = 0
    for a,L in zip(c,F):
        for y in C[(s-a)%m]:
            v = 1<<k
            for x in L:
                T[x+y] ^= v
            k += 1
    return list(T.values()),k


def gen(e,m,a,b,c,h,k=0,s=63841):
    D = 2*e-k
    F = []
    for ci in c:
        L = []
        for z in range(D+1):
            for w in range(D-z+1):
                for y in range(D-z-w+1):
                    x = (ci+h-a*z-b*w-2*y)%m
                    v = D-x-y-z-w
                    if v<0 or max(x,y,z,w)<e:
                        continue
                    s = (1664525*s+1013904223)%(1<<32)
                    if k==0:
                        take = (s<3*(1<<30)) or (v in (0,e) and max(x,y,z,w,v)==D-v)
                    else:
                        take = s >= 1<<31
                    if take:
                        L.append(x + (y<<7) + (z<<14) + (w<<21))
        F.append(L)
    return F


from itertools import combinations
from functools import lru_cache
def AB(e,m,a,b,jhi,jlo,h=0,s=63841,t=63841,typ='A',check=True,verbose=False):
    c=cols(e,a,b,m)
    F=gen(e,m,a,b,c,0,0,s)
    V=gen(e,m,a,b,c,h,jhi-jlo,t)
    def graded(t,cut=0):return grade_lists(t,a,b,m,cut)
    cut=e if typ=='B' else 0
    P,S=graded(jhi,e),graded(jhi-2*e,cut)
    R,C=graded(jlo,e),graded(jlo-2*e,cut)
    K,L=graded(jhi-4*e),graded(jlo-4*e)
    r=0;n=0
    for g in range(m):
        u=(g-h)%m
        H,l=block(P,S,c,F,m,u,u)
        Q,w=block(R,C,c,F,m,g,g)
        U,k=block(R,S,c,V,m,g,u)
        if typ=='A':
            W=H+[x|(y<<l) for x,y in zip(U,Q)]
            want=len(W)
        else:
            W=[x<<w for x in H]+[(x<<w)|y for x,y in zip(U,Q)]
            want=l+w-sum(len(K[(u-i-j)%m])+len(L[(g-i-j)%m])for i,j in combinations(c,2))
        rank0=rank(sorted(W,key=int.bit_count))
        if rank0!=want:
            if verbose: print('failed',e,m,a,b,jhi,jlo,h,s,t,typ,g,rank0,want,want-rank0,flush=True)
            if check: return None
        n+=l+w;r+=rank0
    return r,n
def joint(e,m,a,b,jhi,jlo,h=0,h2=0,s=63841,s1=63841,s2=89454,checked=True):
 c=cols(e,a,b,m)
 F=gen(e,m,a,b,c,0,0,s)
 V=gen(e,m,a,b,c,h,jhi-jlo,s1)
 W=gen(e,m,a,b,c,h2,jhi-jlo,s2)
 P,S=grade_lists(jhi,a,b,m,e),grade_lists(jhi-2*e,a,b,m,e)
 R,C=grade_lists(jlo,a,b,m,e),grade_lists(jlo-2*e,a,b,m,e)
 K,L=grade_lists(jhi-4*e,a,b,m),grade_lists(jlo-4*e,a,b,m)
 r=n=0
 for u in range(m):
  g=(u+h)%m;g2=(u+h2)%m
  H,l=block(P,S,c,F,m,u,u)
  Q,w=block(R,C,c,F,m,g,g)
  Q2,w2=block(R,C,c,F,m,g2,g2)
  U,k=block(R,S,c,V,m,g,u)
  U2,k2=block(R,S,c,W,m,g2,u)
  M=[x<<(w+w2)for x in H]+[(x<<(w+w2))|y for x,y in zip(U,Q)]+[(x<<(w+w2))|(y<<w) for x,y in zip(U2,Q2)]
  want=l+w+w2-sum(len(K[(u-i-j)%m])+len(L[(g-i-j)%m])+len(L[(g2-i-j)%m])for i,j in combinations(c,2))
  z=rank(sorted(M,key=int.bit_count))
  if checked and z!=want:
   print('fail',e,m,u,z,want,flush=True);return
  n+=l+w+w2;r+=z
 return r,n

def ABsingle(e,m,a,b,j,y,s=63841):
    c=cols(e,a,b,m);F=gen(e,m,a,b,c,0,0,s)
    R=grade_lists(j,a,b,m,e)
    C=grade_lists(j-2*e,a,b,m,e if y=='B'else 0)
    total=nc=0
    for g in range(m):
        M,n=block(R,C,c,F,m,g,g)
        total+=rank(sorted(M,key=int.bit_count));nc+=n
    return total,(nc-total-21*comb(j-4*e+4,4) if y=='B'else sum(map(len,R))-total)
from math import comb
def f(t):return comb(t+4,4) if t>=0 else 0
def c(e,t):return sum((-1)**i*comb(4,i)*f(t-i*e) for i in range(5))
def h(d,t):return f(t)-7*f(t-d)+21*f(t-2*d)
def abc(e,d,t):
 N=e**4
 return (N-h(d,t),h(d,t)-N-4*c(e,t-e)+7*c(e,t-d),4*c(e,4*e-5-e)-7*c(e,4*e-5-d))

single=[
(5, 11, 3, 4, 24, 'A', 19850, 0),
(8, 43, 9, 17, 40, 'A', 131655, 0),
(8, 37, 14, 11, 42, 'B', 142177, 0),
(5, 19, 18, 14, 23, 'A', 15925, 1000) ,
(5, 19, 18, 14, 22, 'A', 12425, 1900) ,
(5, 19, 18, 14, 25, 'B', 20118, 0) ,
(5, 19, 18, 14, 26, 'B', 24280, 850) ,
(5, 19, 18, 14, 27, 'B', 28340, 2250) ,
(6, 37, 35, 13, 30, 'A', 45080, 0) ,
(6, 37, 35, 13, 29, 'A', 39238, 386),
(6, 37, 35, 13, 28, 'A', 32445, 2219) ,
(6, 37, 35, 13, 30, 'B', 37758, 0) ,
(6, 37, 35, 13, 31, 'B', 45829, 161),
(6, 37, 35, 13, 32, 'B', 52425, 2490) ,
(7, 43, 9, 17, 34, 'A', 69972, 1442) ,
(7, 43, 9, 17, 33, 'A', 59339, 4305) ,
(7, 43, 9, 17, 36, 'B', 77483, 0) ,
(7, 43, 9, 17, 37, 'B', 89264, 1771),
(7, 43, 9, 17, 38, 'B', 99925, 5572) ,
(8, 89, 77, 22, 39, 'A', 115920, 3394) ,
(8, 89, 77, 22, 38, 'A', 100240, 7594) ,
(8, 89, 77, 22, 43, 'B', 157844, 5081),
]
paired=[
(5, 19, 18, 14, 25, 23, 8, 'A', (40051, 43792)) ,
(5, 29, 28, 19, 26, 22, 15, 'A', (41105, 46655)) ,
(5, 29, 28, 19, 26, 24, 15, 'B', (40740, 46620)) ,
(5, 29, 26, 24, 27, 23, 7, 'B', (42245, 49910)) ,
(6, 37, 35, 13, 30, 29, 14, 'A', (84704, 93100)) ,
(6, 37, 35, 13, 31, 28, 18, 'A', (85728, 95900)) ,
(6, 37, 35, 13, 31, 30, 18, 'B', (83748, 95088)) ,
(6, 37, 35, 13, 32, 29, 18, 'B', (85197, 98238)) ,
(7, 17, 14, 10, 37, 36, 4, 'B', (168518, 193928)) ,
(8, 89, 77, 22, 41, 39, 41, 'A', (264213, 289107)) ,
(8, 89, 77, 22, 42, 38, 41, 'A', (266923, 296485)) ,
(8, 47, 19, 16, 43, 41, 23, 'B', (285600, 329280)) ,
]
for e,m,a,b,j,y,r,v in single:
 assert 2*e<m and j<6*e
 assert ABsingle(e,m,a,b,j,y)==(r,v)
 print('single',e,j,y,r,v,flush=True)
for e,m,a,b,j,k,h0,y,expected in paired:
 assert 2*e<m and j<6*e
 assert AB(e,m,a,b,j,k,h0,63841,63841,y,True,True)==expected
 r,n=expected
 if y=='A':assert r==f(j)-c(e,j)+f(k)-c(e,k)
 else:assert n-r==21*(f(j-4*e)+f(k-4*e))
 print('paired',e,j,k,y,expected,flush=True)
for e,m,a,b,j,k,h1,h2,z in [
 (5,29,28,19,27,25,15,12,(69592,83048)),
 (7,59,11,34,38,35,38,22,(235333,270214))]:
 assert 2*e<m and j<6*e
 assert joint(e,m,a,b,j,k,h1,h2,checked=(e==7))==z
 assert z[1]-z[0]==21*(f(j-4*e)+2*f(k-4*e))+(1234 if e==5 else 0)
 print('joint',e,j,k,z,flush=True)
print('A/B OK')
```
