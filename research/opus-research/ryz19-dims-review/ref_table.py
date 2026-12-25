"""For each odd prime p: the residues n mod p for which (A),(B),(C) hold; and what actually happens (exact common zeros, l<=400) in the failing classes."""
from ref_exact import *
for p in (3,5,7,11,13,17,19,23,29,31,37,41,43):
    good=[r for r in range(p) if ABC(r+p,p)==(True,True,True)]
    print(f"p={p}: good residues n mod p: {good}; 0 good: {0 in good}; -2 good: {p-2 in good}",flush=True)
print("failing classes with a real common zero (n<=60, l<=400):")
for p in (3,5,7,11,13):
    out=[]; tot=0
    for n in range(3,61):
        if n==4: continue
        v=ABC(n,p); b=common(n,p,400)
        if v==(True,True,True): assert not b; tot+=1
        elif b: out.append((n,v,b[:6]))
    print(" p",p,"classes with ABC tested, none has a common zero:",tot,"; accidents:",out,flush=True)
print("controls n=2:",[(p,ABC(2,p),common(2,p,60)[:4]) for p in (3,5,7,11)])
print("controls n=4:",[(p,ABC(4,p),common(4,p,60)[:4],integral4z(4,p)) for p in (3,5,7,11)])
import sys
bad=[]
from flint import fmpz
for k in range(3,200):
    if k==4: continue
    m=2**(k-1)+1
    while m%3==0: m//=3
    if m==1 or m%7==0: bad.append(k)
print("k in 3..199, k!=4, with 2^(k-1)+1 a power of 3 or divisible by 7:",bad)
def ps(N): return [q for q in range(3,N,2) if all(q%d for d in range(3,int(q**.5)+1,2))]
big=0
for p in ps(700):
    assert ABC(p,p)==(True,True,True)
    assert p==3 or (ABC(2*p-2,p)==(True,True,True))==(p!=7),p
    big+=1
print("Lemma 3 (n=0 mod p) and Lemma 4 (n=-2 mod p, fails exactly at p=7) by brute force for",big,"primes p<700: OK")
