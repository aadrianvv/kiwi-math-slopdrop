Complete binary exact replay A (modulus 1201), B and C in pure Python 3.10+. The rank tests use direct elimination on all grade blocks and the nine two-block matrices. Note the auxiliary four-variable restriction check over F₁₀₀₉ is separate.

```python
# Python >= 3.10. Exact binary certificates; no third-party packages.
from itertools import combinations, product
from collections import Counter

def project(x, piv):
    r = 0
    while x:
        j = x.bit_length() - 1
        if j in piv:
            x ^= piv[j]
        else:
            r ^= 1 << j
            x ^= 1 << j
    return r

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

def left_kernel(M):
    # Rows of M, each augmented at its low end by a row of the identity.
    n = len(M)
    p, rels = {}, []
    for i in sorted(range(n), key=lambda i:M[i].bit_count()):
        x = (M[i] << n) | (1 << i)
        while True:
            j = x.bit_length()-1
            if j < n:
                rels.append(x)
                break
            if j not in p:
                p[j] = x
                break
            x ^= p[j]
    return rels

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

def verify_B():
    e,t,m,a,b = 13,69,521,100,236
    c = cols(e,a,b,m)
    F = [[13, 31474944, 33619973, 83592, 83970, 84096, 2228621], [26, 152, 278, 404, 530, 1664, 8405394, 8405520, 27361537, 2230146, 2230272, 14925824], [3328, 27279370, 27279496, 27279622, 2148231, 2148483, 262789, 262915, 263041], [2097174, 2097300, 2097426, 2097552, 2097678, 10502290, 10502416, 27313152, 29458433, 4327042, 212992, 2441474, 2441600], [4196994, 4197120, 6342401, 81936, 82062, 2311426, 2311552, 4456455, 4456707, 12861697, 425984], [8390916, 8391168, 27262976, 2130451, 2130577, 2130829, 2131585, 6505600, 245765, 245891, 8650881, 17055745], [12584581, 12584707, 12584833, 54525952, 6324368, 14729358, 10698887, 10699013, 10699139]]
    R = grade_lists(t,a,b,m,e)
    C = grade_lists(t-2*e,a,b,m,e)
    K = grade_lists(t-4*e,a,b,m)
    allowed = grade_lists(2*e,a,b,m,e)
    assert all(set(L) <= set(allowed[x]) for x,L in zip(c,F))
    r = n = 0
    for g in range(m):
        M,h = block(R,C,c,F,m,g,g)
        v = rank(sorted(M,key=int.bit_count))
        assert v == h - sum(len(K[(g-x-y)%m]) for x,y in combinations(c,2))
        r += v
        n += h
    assert (r,n) == (923433,1049118)
    print("B",r,n,flush=True)


def moved_forms(e,m,a,b,c,h):
    assert h in (0,459)
    s = 63841
    D = 2*e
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
                    if h==0:
                        take = (s<3*(1<<30)) or (v in (0,e) and max(x,y,z,w,v)==D-v)
                    else:
                        take = s >= 1<<31
                    if take:
                        L.append(x + (y<<7) + (z<<14) + (w<<21))
        F.append(L)
    return F

def verify_A():
    e,t,m,a,b = 21,109,1201,310,1144
    c = cols(e,a,b,m)
    assert c == [21,42,84,505,1010,4,8]
    F = moved_forms(e,m,a,b,c,0)
    U = moved_forms(e,m,a,b,c,459)
    assert list(map(len,F)) == [43,41,33,31,32,38,35]
    assert list(map(len,U)) == [21,17,23,23,21,18,21]
    assert list(map(sum,F)) == [1001864247,802839170,456625345,656891028,
                                 549638966,859657600,758473366]
    R = grade_lists(t,a,b,m,e)
    C = grade_lists(t-2*e,a,b,m)
    assert sum(map(len,R)) == 6244259
    ranks = []
    deficit = {}
    for g in range(m):
        M,_ = block(R,C,c,F,m,g,g)
        r = rank(sorted(M,key=int.bit_count))
        ranks.append(r)
        if len(M)>r:
            deficit[g] = len(M)-r
    print("A base",sum(ranks),deficit,flush=True)
    assert sum(ranks)==6244249
    assert deficit=={375:1,683:1,684:1,685:1,991:1,992:1,993:2,994:1,995:1}
    gains = {}
    for g in deficit:
        s = (g-459)%m
        P,w = block(R,C,c,F,m,s,s)
        U0,k = block(R,C,c,U,m,g,s)
        Q,_ = block(R,C,c,F,m,g,g)
        assert w==k and len(U0)==len(Q)
        N = P + [v | (q<<w) for v,q in zip(U0,Q)]
        gains[g] = rank(sorted(N,key=int.bit_count))-ranks[s]-ranks[g]
    assert gains==deficit
    print("A gains",gains,"combined",sum(ranks)+sum(gains.values()),flush=True)

def verify_C():
    e,m = 23,529
    c = [391,434,377,272,36,516,394]
    def add(x,y):
        return (x%23+y%23)%23 + 23*((x//23+y//23)%23)
    def gr(u):
        x,y,z,w = u
        return (x+11*z+4*w)%23+23*((y+10*z+7*w)%23)
    def sub(g,a):
        return (g%23-a%23)%23+23*((g//23-a//23)%23)
    def basis(t):
        L = [[] for i in range(m)]
        for u in product(range(e),repeat=4):
            if sum(u)<=t:
                L[gr(u)].append(u)
        return L
    X,Y,V = basis(45),basis(68),basis(23)
    assert 0 not in c # Pure x_i^23 terms have grade zero, hence irrelevant.
    s = 63841
    B = []
    for i in range(4):
        entry = []
        for a in c:
            terms = []
            for u in V[a]: # already lexicographic
                s = (1664525*s+1013904223)%(1<<32)
                if s >= 1<<31:
                    terms.append(u)
            entry.append(terms)
        B.append(entry)
    r = n = 0
    for g in range(m):
        k = len(Y[g])
        dic = {u:i for i,u in enumerate(Y[g])}
        M = []
        for j,a in enumerate(c):
            for x,y,z,w in X[sub(g,a)]:
                v = 0
                for i in range(4):
                    for X1,Y1,Z1,W1 in B[i][j]:
                        u = ((x+X1)%e,(y+Y1)%e,(z+Z1)%e,(w+W1)%e)
                        v ^= 1 << (i*k+dic[u])
                M.append(v)
        q = rank(sorted(M,key=int.bit_count))
        assert q == len(M)
        r += q
        n += 4*k
    assert (r,n)==(1064532,1083944)
    print("C",r,n,flush=True)

if __name__=="__main__":
    verify_B()
    verify_C()
    verify_A()
```


Additional standalone checks: cycle test and four-variable reduction over the field of 1009 elements. These also use only Python standard arithmetic.

```python
from itertools import permutations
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
```
