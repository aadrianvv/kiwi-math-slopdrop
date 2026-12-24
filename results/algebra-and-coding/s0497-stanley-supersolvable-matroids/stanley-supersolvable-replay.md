# Exact small replays for the supersolvable matroid nesting theorem

This standalone Python script independently counts h-coefficients by binary-vector ranks of every independent face after contraction. It constructs the actual ideals, tests integer counts, all divisors, pure extension and every inclusion between flats. It uses no external packages. The Fano sweep includes all choices of at least two of the eight outside points, not a random sample. It uses the simplified rank-two base and also checks the rank-one parallel-class h-vector.

Observed output:

```
Fano augmentations 247 flats 13839 total ideal elements counted over contractions 491375
rank-one parallel class (1, 6)
path power 6 3 flats 150 h (1, 7, 28, 74, 124, 102)
path power 7 3 flats 481 h (1, 9, 45, 152, 355, 532, 394)
```

```python
from functools import lru_cache
from itertools import combinations
from math import comb

def masks(n):
    return range(1<<n)
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m^=u
def insert(v,P):
    while v:
        j=v.bit_length()-1
        if P[j]: v^=P[j]
        else:
            P[j]=v
            return True
    return False

class Mat:
    def __init__(self,V,X):
        self.v=V;self.x=X;self.n=len(V);self.full=(1<<self.n)-1
        self.W=max(V,default=0).bit_length()
        self.r=self.rank(self.full)
        self.flats=[a for a in masks(self.n) if self.close(a)==a]
    @lru_cache(None)
    def rank(self,a):
        P=[0]*self.W
        return sum(insert(self.v[i],P) for i in bits(a))
    @lru_cache(None)
    def close(self,a):
        P=[0]*self.W
        for i in bits(a):insert(self.v[i],P)
        m=a
        for j in bits(self.full^a):
            v=self.v[j]
            while v and P[v.bit_length()-1]:v^=P[v.bit_length()-1]
            if not v:m|=1<<j
        return m
    def restrict(self,h):
        return Mat([self.v[i] for i in bits(h)],[self.x[i] for i in bits(h)])
    def mod_h(self,h):
        return self.rank(h)+1==self.r and all(self.rank(h)+self.rank(f)==self.rank(h&f)+self.rank(h|f) for f in self.flats)
    def connected(self):
        return all(self.rank(a)+self.rank(self.full^a)>self.r for a in masks(self.n) if a and a<self.full)
    def h(self,f):
        q=self.r-self.rank(f); a=[0]*(q+1)
        out=list(bits(self.full^f))
        for j in range(q+1):
            for J in combinations(out,j):
                if self.rank(f|sum(1<<i for i in J))==self.rank(f)+j:a[j]+=1
        return tuple(sum(a[j]*(-1)**(i-j)*comb(q-j,i-j) for j in range(i+1)) for i in range(q+1))

# Monomials are sorted tuples of variable IDs.
def times(a,b):
    return tuple(sorted(a+b))
def monoms(V,d):
    from itertools import combinations_with_replacement
    return set(combinations_with_replacement(V,d))

def cert(M,flag):
    if M.r<=2:
        assert M.connected() and M.r==2
        V=tuple(('base',i) for i in range(M.n-2))
        return {f:set().union(*(monoms(V,j) for j in range(M.r-M.rank(f)+1))) for f in M.flats}
    h=flag[-1];assert M.mod_h(h)
    H=M.restrict(h);hb=list(bits(h))
    low=[sum(1<<i for i,b in enumerate(hb) if g>>b&1) for g in flag[:-1]]
    K=cert(H,low)
    def KH(d):
        return K[sum(1<<i for i,b in enumerate(hb) if d>>b&1)]
    O=list(bits(M.full^h));a0=O[0];o=M.full^h
    V={i:('priv',M.x[i]) for i in O[1:]}
    AF=list(range(1<<len(O)))
    AF=[sum(1<<O[i] for i in bits(a)) for a in AF]
    I={}
    for f in M.flats:
        out=set()
        if f&h==f:
            for a in AF:
                if a==1<<a0 or M.rank(f|a)!=M.rank(f)+a.bit_count():continue
                pr=tuple(V[i] for i in bits(a) if i!=a0)
                if a>>a0&1:pr=pr+(pr[0],)
                d=M.close(f|a)&h
                out.update(times(pr,u) for u in KH(d))
        else:
            b=min(bits(f&o)) if not (f>>a0&1) else None
            for j in AF:
                if f&j or M.rank(f|j)!=M.rank(f)+j.bit_count():continue
                pr=tuple(V[b if i==a0 else i] for i in bits(j))
                d=M.close(f|j)&h
                out.update(times(pr,u) for u in KH(d))
        I[f]=out
    for f,X in I.items():
        q=M.r-M.rank(f)
        assert tuple(sum(len(a)==i for a in X) for i in range(q+1))==M.h(f),(M.v,f)
        assert max(map(len,X))==q
        for a in X:
            for i in range(len(a)):assert a[:i]+a[i+1:] in X,(M.v,f,a)
            if len(a)<q:assert any(times(a,(y,)) in X for y in {y for b in X for y in b}),(M.v,f,a)
        for g in I:
            if f&g==f:assert I[g]<=X,(M.v,f,g,I[g]-X)
    return I

# All 247 possible augmentations of a Fano hyperplane
# by at least two of the eight simple binary outside points.
npass=flats=moncount=0
for m in masks(8):
    if m.bit_count()<2:continue
    V=list(range(1,8))+[8+i for i in bits(m)]
    M=Mat(V,list(range(len(V))))
    I=cert(M,[7,127])
    npass+=1;flats+=len(I);moncount+=sum(map(len,I.values()))
    Mat.rank.cache_clear();Mat.close.cache_clear()
print('Fano augmentations',npass,'flats',flats,'total ideal elements counted over contractions',moncount)
# The unique simple rank-one contraction with d>=2 surviving
# elements is a parallel class: h=(1,d-1), exact base monomial check.
R=Mat([1]*7,list(range(7)))
assert R.h(0)==(1,6) and R.h(R.full)==(1,)
print('rank-one parallel class',R.h(0))
# Two chordal graphic matrix fixtures, including nonempty alias transitions.
for n,k in [(6,3),(7,3)]:
    E=[(i,j) for j in range(1,n) for i in range(max(0,j-k),j)]
    V=[(1<<i)^(1<<j) for i,j in E]
    M=Mat(V,list(range(len(V))))
    flag=[sum(1<<i for i,(_,b) in enumerate(E) if b<h) for h in range(3,n)]
    I=cert(M,flag)
    print('path power',n,k,'flats',len(I),'h',M.h(0))
```
