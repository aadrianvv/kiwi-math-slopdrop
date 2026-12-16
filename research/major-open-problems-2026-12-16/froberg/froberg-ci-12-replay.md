# Finite elimination replay for froberg-ci-12.md

Every calculation uses a bare Python 3.10+ interpreter, with assertions enabled. No archived residuals, random searches, third-party libraries, or coefficient preconditioning are required. The binary rank function performs ordinary Gaussian elimination on packed vectors using xor. The auxiliary four-variable ranks use the prime 1009.

A/B: the cyclic grading is modulo 181, variable weights (1,2,53,39,0), column grades 12·(1,2,4,53,106,39,78) reduced modulo 181. The perturbation tuple V has column grades shifted by 107. Thus its paired matrix is a sum of independent blocks joining grade g−107 in the first group to grade g in the second. The degree-t exponent tuple u is packed as u₁+128u₂+128²u₃+128³u₄ (u₅ implicit); no multiplication here reaches exponent 128. The first four exponents have maximum at least 12 exactly on the pure-power ideal. The LCG seed 63841 is reset once per tuple, not per column, and is advanced for every eligible term in the explicit nested-loop order.

C: the grading is (ℤ/12)², encoded by u+12v, with variable weights (1,0),(0,1),(5,9),(4,2),(0,0). In each degree t the basis exponents satisfy u∈{0,…,11}⁴, |u|≤t, with u₅ implicit. Multiplication reduces each of the first four coordinates modulo 12 using x_i¹²=x₅¹². The three matrices B₀,U,W use column grades (118,128,52,104,66,110,3) shifted respectively by 0,79,38 in this group. Each seed resets once per matrix; entries are row-major and eligible basis exponents in ascending lex order. The replay below assembles all five triple matrices by blocks directly, not by projection on a sampled kernel.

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

def check_AB():
    e,m,a,b=12,181,53,39
    c=cols(e,a,b,m)
    F=gen(e,m,a,b,c,0)
    V=gen(e,m,a,b,c,107,2)
    assert list(map(len,F))==[33,36,31,27,28,32,29]
    assert list(map(len,V))==[8,7,14,10,16,15,9]
    def graded(t,cut=0):
        return grade_lists(t,a,b,m,cut)
    for t,cut,target in [(61,0,656304),(64,12,703605)]:
        R=graded(t,e)
        C=graded(t-24,cut)
        r=n=0
        for g in range(m):
            M,h=block(R,C,c,F,m,g,g)
            r+=rank(sorted(M,key=int.bit_count))
            n+=h
        assert r==target
        if t==61:
            assert r==sum(map(len,R))
        else:
            assert n==805350 and n-r==21*comb(20,4)
        print(t,r,n,flush=True)

    P,S=graded(62,e),graded(38)
    R,C=graded(60,e),graded(36)
    r=0
    for g in range(m):
        u=(g-107)%m
        H,l=block(P,S,c,F,m,u,u)
        Q,_=block(R,C,c,F,m,g,g)
        U,k=block(R,S,c,V,m,g,u)
        assert k==l
        W=H+[x|(y<<l) for x,y in zip(U,Q)]
        assert rank(sorted(W,key=int.bit_count))==len(W)
        r+=len(W)
    assert r==1314624
    print('paired',r,flush=True)

def add(g,h):
 return (g%12+h%12)%12+12*((g//12+h//12)%12)
def sub(g,h):
 return (g%12-h%12)%12+12*((g//12-h//12)%12)
def grid(w):
 a,b,c,d=w
 B={t:[[] for _ in range(144)] for t in [9,10,12,21,22,23,33,34,35]}
 for u in product(range(12),repeat=4):
  h=sum(u)
  if h>35:continue
  x,y,z,l=u
  g=(x+a*z+c*l)%12+12*((y+b*z+d*l)%12)
  for t in B:
   if t>=h:B[t][g].append(u)
 return B

def forms(B,cols,deg,h,seed,cut=2):
 Y=[]
 s=seed
 for i in range(4):
  R=[]
  for a in cols:
   L=[]
   for u in B[deg][add(a,h)]:
    s=(1664525*s+1013904223)%(1<<32)
    if s>=cut*(1<<30):L.append(u)
   R.append(L)
  Y.append(R)
 return Y
def mat(B,cols,F,u,v,g,h,i=4):
 D={y:n for n,y in enumerate(B[v][g])}
 off=len(D)
 M=[]
 for j,a in enumerate(cols):
  for x in B[u][sub(sub(g,h),a)]:
   z=0
   for r in range(4):
    for y in F[r][j]:
     p=((x[0]+y[0]+(i==0))%12,(x[1]+y[1]+(i==1))%12,
        (x[2]+y[2]+(i==2))%12,(x[3]+y[3]+(i==3))%12)
     z^=1<<(r*off+D[p])
   M.append(z)
 return M

def check_C():
    w=[5,9,4,2]
    c=[118,128,52,104,66,110,3]
    wt=[1,12,w[0]+12*w[1],w[2]+12*w[3],0]
    B=grid(w)
    F=forms(B,c,12,0,63841)
    U=forms(B,c,10,79,63841)
    W=forms(B,c,9,38,63841)
    assert [[sum(map(len,r)) for r in A] for A in (F,U,W)]==[
        [43,44,44,43],[23,24,25,23],[17,18,18,19]]
    rr=kk=0
    for g in range(144):
        M=mat(B,c,F,22,34,g,0)
        assert rank(M)==len(M)
        rr+=len(M)
        Z=mat(B,c,F,23,35,g,0)
        kk+=len(Z)-rank(Z)
    assert rr==76622 and kk==3667
    print('22 rank',rr,'23 kernel',kk,flush=True)
    for i,wi in enumerate(wt):
        h=add(38,wi)
        n=0
        for g in range(144):
            p,q=sub(g,79),sub(g,h)
            P=mat(B,c,F,23,35,p,0)
            Q=mat(B,c,F,23,35,q,0)
            R=mat(B,c,F,21,33,g,0)
            A=mat(B,c,U,23,33,g,79)
            D=mat(B,c,W,23,33,g,h,i)
            assert len(P)==len(A) and len(Q)==len(D)
            r=4*len(B[33][g])
            s=r+4*len(B[35][p])
            T=R+[a|(b<<r) for a,b in zip(A,P)]+[a|(b<<s) for a,b in zip(D,Q)]
            assert rank(T)==len(T)
            n+=len(T)
        assert n==237790
        print('triple',i+1,n,flush=True)

def check_aux():
    V=[(2,0,0,0,0),(0,2,0,0,0),(0,0,2,0,0),(0,0,0,2,0),
       (1,0,0,0,1),(0,1,0,0,1),(0,0,1,1,0)]
    assert min(sum(max(P[j][k]+P[j-1][k] for j in range(r)) for k in range(5))
               for r in range(3,8) for P in permutations(V,r)) == 6
    def mons(t):
        for x in range(t+1):
            for y in range(t-x+1):
                for z in range(t-x-y+1):
                    yield x,y,z,t-x-y-z
    def red(t):
        return [u for u in mons(t) if max(u)<8]
    p = 1009
    s = 63841
    forms = []
    for i in range(2):
        L = []
        for u in mons(8):
            if max(u)>=5:
                s = (1664525*s+1013904223)%(1<<32)
                L.append((u,s%p))
        forms.append(L)
    for t,expected in [(13,(336,112,112)),(18,(246,492,246))]:
        R = {u:i for i,u in enumerate(red(t))}
        H = {}
        n = 0
        for L in forms:
            for m in red(t-8):
                n += 1
                v = [0]*len(R)
                for u,c in L:
                    w = tuple(a+b for a,b in zip(u,m))
                    if w in R:
                        v[R[w]] = c
                for i in range(len(v)):
                    if v[i]==0:
                        continue
                    if i not in H:
                        a = pow(v[i],-1,p)
                        H[i] = [(a*b)%p for b in v]
                        break
                    v = [(x-v[i]*y)%p for x,y in zip(v,H[i])]
        print("restriction",t,len(R),n,len(H))
        assert (len(R),n,len(H))==expected
    
check_aux()
check_C()
check_AB()
```
