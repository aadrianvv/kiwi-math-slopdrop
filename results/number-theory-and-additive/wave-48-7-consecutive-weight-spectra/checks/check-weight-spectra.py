from itertools import product, permutations

def scores(w):
    # Subset DP: encode the attainable sums as a bit set.
    n=len(w)
    dp=[0]*(1<<n)
    dp[0]=1
    for mask in range(1,len(dp)):
      u=w[mask.bit_count()-1]
      j=mask
      while j:
        bit=j&-j
        dp[mask]|=dp[mask^bit]<<(u*bit.bit_length())
        j^=bit
    return dp[-1]

total=bad=0
for n in range(1,11):
  for inc in product(range(2),repeat=n-1):
    w=[0]
    for v in inc:w.append(w[-1]+v)
    lo=sum(a*(n-i) for i,a in enumerate(w))
    hi=sum(a*(i+1) for i,a in enumerate(w))
    expected=((1<<(hi+1))-1)^((1<<lo)-1)
    if w[-1]==2 and w.count(0)==w.count(2)==1:
      expected^=1<<((hi+lo)//2)
      bad+=1
    assert scores(w)==expected,(n,w)
    if n<=6:
      brute={sum(x*y for x,y in zip(w,a)) for a in permutations(range(1,n+1))}
      assert sum(1<<j for j in brute)==expected
    total+=1
print(total,"exact weight spectra checked; the",bad,"exceptional vectors have only their predicted midpoint hole.")
