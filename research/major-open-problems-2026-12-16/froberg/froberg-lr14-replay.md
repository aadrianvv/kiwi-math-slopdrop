# Exact replay for froberg-lr14.md

Self-contained Python 3.10+, assertions enabled; no imports outside the standard library. The A/B setup follows the cyclic grading and packed elimination code of froberg-ci-12-replay.md with smaller parameters and new shifts. The first four monomial coordinates are packed into 7-bit fields; the fifth is implicit from total degree and no carry inside a field is possible here. The cyclic grading has weights (1,2,a,b,0) modulo m. Column grades c and shift h determine the two row blocks joined by a lower off-diagonal perturbation of grade c+h. For B single, and each of the four paired tests, the final loops state the exact tuple and ranks. C uses the grid Q₀, weights (1,2,3,4,0) mod 7, all seven column grades and no shift. All input selections and seeds are contained below. The block ranks are over F₂; this is separate from strong Lefschetz on the residue rings in characteristic zero.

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

def B36(e=7,m=43,a=9,b=17,j=36):
    c=cols(e,a,b,m);F=gen(e,m,a,b,c,0)
    R=grade_lists(j,a,b,m,e)
    C=grade_lists(j-2*e,a,b,m,e)
    total=nc=0
    for g in range(m):
        M,n=block(R,C,c,F,m,g,g)
        total+=rank(sorted(M,key=int.bit_count));nc+=n
    return total,nc,nc-total,21*comb(j-4*e+4,4)
from itertools import product
from collections import Counter
def rank_C(rows):
    piv={}
    for x in sorted(rows,key=int.bit_count):
        while x:
            i=x.bit_length()-1
            if i not in piv:
                piv[i]=x;break
            x^=piv[i]
    return len(piv)
def Ctest(e=7,w=(1,2,3,4),c=range(7),seed=63841,h=0):
    B={t:[[] for _ in range(e)] for t in (e,e-2,2*e-1,3*e-1,2*e-2,3*e-2,2*e-3,3*e-3)}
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
    F=form(e,0);V=form(e-2,h)
    T=P=0
    for a in range(e):
        Z=M(2*e-2,3*e-2,a,F)
        if rank_C(Z)!=len(Z):return 'first',a,len(Z),rank_C(Z)
        Q=M(2*e-3,3*e-3,a,F)
        W=M(2*e-1,3*e-1,(a-h)%e,F)
        U=M(2*e-1,3*e-3,a,V,h)
        Y=Q+[x|(y<<(4*len(B[3*e-3][a]))) for x,y in zip(U,W)]
        if rank_C(Y)!=len(Y):return 'second',a,len(Y),rank_C(Y)
        T+=len(Z);P+=len(Y)
    return T,P

assert B36()==(77483,87878,10395,10395)
for m,a,b,j,k,h,y,want in [
 (41,29,9,35,34,22,'A',(151264,162932)),
 (47,11,13,36,33,22,'A',(152633,166635)),
 (43, 9,17,37,35, 9,'B',(155953,177898)),
 (59,11,34,38,34,36,'B',(158907,184338))]:
 ans=AB(7,m,a,b,j,k,h,63841,63841,y,True,True)
 print(y,j,k,ans,flush=True)
 assert ans==want
assert Ctest()==(9212,18375)
print('all checks passed')
```
