from functools import lru_cache
from math import comb, exp

def brute(n):
    @lru_cache(None)
    def f(left,last,rise):
        if not any(left):return 1
        sol=0
        for a,k in enumerate(left):
            if k and (last<0 or (a>last if rise else a<last)):
                sol+=f(left[:a]+(k-1,)+left[a+1:],a,(not rise) if last>=0 else True)
        return sol
    return f((2,)*n,-1,True)

def row(A):
    B=[0]*(len(A)+1)
    for j,a in enumerate(A):
        if j: B[j-1]+=j*(2*j-1)*a
        B[j]+=4*j*j*a
        B[j+1]+=(j+1)*(2*j+1)*a
    return B

known=[1,0,1,4,53,936,25325,933980,45504649,2824517520,217690037497,20394614883316,2282650939846781]
A=[1]
E=[1]
for n in range(1,151):
    A=row(A)
    if n<=7:assert A[0]==brute(n)
    if n<len(known):assert A[0]==known[n]
    E.append(sum((-1)**(n-i+1)*comb(2*n,2*i)*E[i] for i in range(n)))
    if n in [20,50,100,150]:
        print(n,A[0]*2**n/E[n], 'scaled ratio error', n*(A[0]*2**n/E[n]-exp(-.5)))
print('Seven independent exact subset-multiset replays and twelve OEIS terms agreed.')
