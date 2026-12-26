"""Computes the source-character-free upper bound for twist energy via
an integer coefficient recurrence, without enumerating cycle partitions.
"""
from math import factorial,comb,prod
from pathlib import Path
import math,re,sys,json
def pairing(b):
    return factorial(2*b)//(2**b*factorial(b))
def expected_centralizer_square(n):
    dp=[0]*(n+1);dp[0]=1
    for j in range(1,n+1):
        poly=[0]*(n+1)
        for b in range(n//(2*j)+1):
            for a in range((n-2*j*b)//j+1) if j%2 else [0]:
                poly[j*(a+2*b)]+=comb(a+2*b,2*b)*pairing(b)*j**b
        dp=[sum(dp[k-i]*poly[i] for i in range(k+1) if poly[i]) for k in range(n+1)]
    return dp[n]
def involutions(n):
    return sum(comb(n,2*b)*pairing(b) for b in range(n//2+1))
def dimension(l):
    n=sum(l)
    return factorial(n)//prod(l[i]-j+sum(x>j for x in l[i+1:]) for i in range(len(l)) for j in range(l[i]))
def upper(n,d):
    N=factorial(n);S=expected_centralizer_square(n);I=involutions(n)
    return N*(S-I)+d*d*I
def partitions(n, top=None):
    if n==0:
        yield ()
    else:
        for k in range(min(n,top or n),0,-1):
            for rest in partitions(n-k,k):
                yield (k,)+rest

def centralizer(parts):
    from collections import Counter
    return prod(j**a*factorial(a) for j,a in Counter(parts).items())

def squared_class(parts):
    return tuple(sorted((q for k in parts for q in ([k] if k%2 else [k//2,k//2])),reverse=True))

def verify(n,d):
    N=factorial(n)
    terms=[(N//centralizer(r),centralizer(squared_class(r))) for r in partitions(n)]
    assert sum(w for w,_ in terms)==N
    assert sum(w*z for w,z in terms)==N*expected_centralizer_square(n)
    assert sum(w*min(d*d,z) for w,z in terms)<=upper(n,d)

if __name__=='__main__':
    import argparse
    default=Path(__file__).resolve().parents[2]/'KiwiLean/S0047/FiniteSources.lean'
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources',type=Path,default=default)
    parser.add_argument('--verify',type=int,default=37)
    args=parser.parse_args()
    source=args.sources.read_text().split('def sourceTable')[1].split('def finiteSourceRows')[0]
    sources=[tuple(map(int,re.findall(r'\d+',x))) for x in re.findall(r'\[([0-9,]+)\]',source)]
    for n in range(26,65):
        d=dimension(sources[n-10]);U=upper(n,d)
        print(n,'U/N',U/factorial(n),'involutions',involutions(n),flush=True)
    if args.verify:
        n=args.verify; verify(n,dimension(sources[n-10])); print(f'n{n}: exact direct enumeration agrees with the DP, and character cap holds')
