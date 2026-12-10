# Verify every small exact rational orbit that actually has a rotational return.
from math import gcd

def one_cycle(n,r,i):
    a=i
    for steps in range(1,n+2):
        a=0 if a==i else ((a-(a>i)+n-r)%n)+1
        if a==i:return steps==n+1
    raise AssertionError

trim=large=0
for N in range(4,101):
    for r in range(2,N-1):
        D=gcd(N,r)
        M=N//D
        u=pow(-r//D,-1,M)
        for q in range(2,M+1):
            order=sorted(range(q),key=lambda j:j*u%M)
            t=order[1]
            if any(order[j]!=j*t%q for j in range(q)):continue
            L=q*D
            for sign,cap in ((1,N-r),(-1,r)):
                if L<=cap:
                    g=gcd(L,D*t+sign); K=L-g+1
                    assert one_cycle(N-1,r,r+sign*(K-1)),(N,r,q,sign,t,K)
                    trim+=1
        if N>2*D:
            sign=1 if r<=N-r else -1
            for a in range(D):
                i=r+sign*(D+a-1)
                assert one_cycle(N-1,r,i)==(a%2==0),(N,r,D,a)
                large+=1
print(trim,'trimming checks and',large,'large-gcd checks passed')
