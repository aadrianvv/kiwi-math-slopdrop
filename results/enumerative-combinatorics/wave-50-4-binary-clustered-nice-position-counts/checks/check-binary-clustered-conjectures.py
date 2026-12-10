from math import gcd
from collections import Counter

def orbit(n,r,i):
    # Rank by full sorting of sentinel-augmented word.
    w='b'*r+'a'*(n-r)
    v=w[:i]+'$'+w[i:]
    inv=sorted(range(n+1),key=v.__getitem__)
    j=inv[0]; count=1
    while j:
        j=inv[j]; count+=1
    return count==n+1

data={}
for n in range(2,81):
    desc={r:{i for i in range(n+1) if orbit(n,r,i)} for r in range(1,n)}
    data[n]=desc
    count=Counter(map(len,desc.values()))
    assert count[1]==1,(n,desc)
    if n%2==0 and n>=8: assert count[2]==0
    if n%2==1: assert [r for r,S in desc.items() if len(S)==2]==[(n+1)//2]
    if n>=5: assert [r for r,S in desc.items() if len(S)==(n+1)//2]==[2,n-1]
    for r in range(2,n):
        S=desc[r]; d=gcd(n,r); D=gcd(n+1,r)
        assert S=={n+1-i for i in desc[n+1-r]}
        assert min(S)==d and max(S)==n+1-gcd(n,r-1)
        assert {r-D+1,r+D-1}<=S
        if d>1: assert d+2 in S
print(sum(len(desc)*(n+1) for n,desc in data.items()), 'independent binary rank comparisons passed')
