"""Brute-force witnesses for both complete enumerator equality classifications."""
from collections import Counter
import sys
from pathlib import Path
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parent))
from composition_rank_screen import brute,coeff

def words(w):
    S={()}
    for a in w:
        S|={s+(k,) for s in tuple(S) for k in range(1,a+1)}
    return S

def signature(w):
    if not w:return ()
    m=max(w); l=0; blocks=[]
    for i,a in enumerate(w):
        if a==m:
            blocks.append(signature(w[l:i])); l=i+1
    blocks.append(signature(w[l:]))
    return (m,tuple(sorted(blocks)))

def eqcheck(pair,p,q):
    f,g=pair
    assert f.setdefault(p,q)==q, (p,q)
    assert g.setdefault(q,p)==p, (p,q)

def mul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B): C[i+j]+=a*b
    return C

def binary(w):
    runs=[0]
    for a in w:
        if a==1:runs[-1]+=1
        else:runs.append(0)
    return tuple(sorted(sum(((0,0) if r==2 else (r,) for r in runs),()))),runs

def compose(n,L=()):
    if n==0: yield L;return
    for a in range(1,min(2,n)+1):
        yield from compose(n-a,L+(a,))

rg=({},{}); count=0
for d in range(8):
    for w in product(range(1,4),repeat=d):
        p=tuple(sorted(Counter(tuple(s.count(a) for a in range(1,4)) for s in words(w)).items()))
        eqcheck(rg,p,signature(w)); count+=1
print(count,'ternary hosts: exact refined subword polynomials vs recursive signatures, both directions,',len(rg[0]),'classes')

bp=[1]+[0]*22
for r in [2,3,*range(5,23)]:
    for m in range(r,len(bp)):
        bp[m]+=bp[m-r]

count=0
for n in range(21):
    rg=({}, {})
    for w in compose(n):
        F=coeff(w)
        if n<=13:assert F==brute(w)
        cr,runs=binary(w); eqcheck(rg,tuple(F),cr)
        B=[1]
        for r in runs:
            f=[0]*(r+3)
            for i in range(2,r+3):f[i]=1
            f[r+1]+=1
            B=mul(B,f)
        test=mul([1,-1,-1],F)
        assert [1-test[0],*[-v for v in test[1:]]]==B
        count+=1
    assert len(rg[0])==bp[n+2],(n,len(rg[0]),bp[n+2])
print(count,'binary hosts: private-factor classification and partition counts through total weight 20')
