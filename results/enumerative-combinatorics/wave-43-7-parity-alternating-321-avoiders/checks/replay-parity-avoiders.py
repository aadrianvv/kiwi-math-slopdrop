"""FIFO-parity counter; independent brute-force and published coefficients."""
from collections import defaultdict
from itertools import permutations
import sys
from random import Random

def count(n, flip=0, stats=False):
    # bits at queue head are least significant, explicit height retains zeros.
    D={(0,0,0):1}
    visited=1
    for t in range(1,n+1):
        p=t&1
        Z=defaultdict(int)
        for (h,A,B),m in D.items():
            for a,b in ((0,0),(0,1),(1,0),(1,1)):
                if b and (not h or (A&1)^p^flip): continue
                if not a:
                    if h:
                        if (B&1)^p^flip:continue
                    elif b or flip:continue
                k=h+a-b
                if k>n-t:continue
                AA=(A | (p<<h) if a else A)>>b
                BB=(B | (p<<h) if not b else B)>>(1-a)
                if k:
                    def future_fit(seq):
                        # one slot per bit; an equal adjacent bit costs one extra.
                        repeats=k-1-((seq^(seq>>1))&((1<<(k-1))-1)).bit_count()
                        miss=(seq&1)^flip^(1-p)
                        return k+repeats+miss <= n-t
                    if not (future_fit(AA) and future_fit(BB)):continue
                Z[k,AA,BB]+=m
        D=Z; visited+=len(D)
    ans=D.get((0,0,0),0)
    return (ans,visited) if stats else ans

def brute(n,pat):
    ans=0
    for p in permutations(range(1,n+1)):
        if any((i^x)&1 for i,x in enumerate(p,1)):continue
        if not any((p[i]>p[j]>p[k] if pat==321 else p[i]<p[j]<p[k])
                   for i in range(n) for j in range(i+1,n) for k in range(j+1,n)):
            ans+=1
    return ans

if __name__=='__main__':
    source=[1,1,1,1,2,3,6,11,22,44,89,185,382,808,1702,3635,7779,16736,36229,78466,171238,373203,819186,1795611,3958662,8721086,19294525,42691298,94733886,210379132,468084856,1042703207,2325575076,5193931583,11609749877,25986720374,58203955771]
    for n,z in enumerate(source):
        assert count(n)==z,(n,z,count(n))
    from fractions import Fraction
    indecomp=[0]
    for n in range(1,len(source)):
        indecomp.append(source[n]-sum(indecomp[j]*source[n-j] for j in range(1,n)))
    assert sum(indecomp[j]*Fraction(10,21)**j for j in range(1,len(indecomp)))>1
    witnesses=[]
    for n in range(10):
        assert count(n)==brute(n,321)
        t=count(n,n%2==0)
        assert t==brute(n,123)
        witnesses.append(t)
    print("37 published 321 coefficients and 20 independent brute-force comparisons passed")
    print("123 coefficients through order nine:",witnesses)
    for n in ([int(x) for x in sys.argv[1:]] or [30,36,40,44]):
        print(n,count(n,stats=True),flush=True)
