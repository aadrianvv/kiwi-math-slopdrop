"""Exact small-support root-fibre envelope for a symmetric-group source row.
Does NOT constitute a checked degree certificate. All numbers are integers.
Run next to audit27.py. E.g. python root_fibre_gate.py 8,6,4,3,2,2,1,1 --check
"""
from collections import Counter
from functools import cache
from math import comb,factorial,prod
from audit27 import char,parts,class_size,square
import sys,json

@cache
def local(j,a):
    # b pairs of equal j-cycles are interlaced as 2j-cycles of a square root.
    return sum(comb(a,2*b)*factorial(2*b)//(2**b*factorial(b))*j**b
        for b in range(a//2+1) if j%2==1 or 2*b==a)

def rootcount(row):return prod(local(j,a) for j,a in Counter(row).items())

def support_maxima(n):
    # No 1-cycles are allowed on this support. Each DP step processes a new length.
    prev=[1]+[0]*n
    for j in range(2,n+1):
        prev=[max(prev[s-j*a]*local(j,a) for a in range(s//j+1)) for s in range(n+1)]
    return [local(1,n-s)*z for s,z in enumerate(prev)]

def budget(src,k,dp=None):
    n=sum(src);N=factorial(n);dp=dp or support_maxima(n);K=max(dp[k+1:],default=0);raw=0;en=0;records=[]
    for s in range(k+1):
        for p in parts(s,s):
            if 1 in p:continue
            row=p+(1,)*(n-s);r=rootcount(row)
            if r==0:continue
            x=char(src,row);w=class_size(row);en+=w*x*x;raw+=r*w*x*x;records.append((p,w,r,x))
    assert en<=N
    return {'moved_at_most':k,'number_of_pinned_types':len(records),'max_unpinned_root_count':K,'remaining_source_energy':N-en,'known_twisted_energy':raw,'twisted_energy_upper':raw+K*(N-en)}

def exact_check(src,d):
    n=sum(src); rr=parts(n,n);weights={p:class_size(p) for p in rr};from_square=Counter();u=0
    for p,w in weights.items():
        q=square(p);from_square[q]+=w;u+=w*char(src,q)**2
    for q,w in weights.items():assert from_square[q]==w*rootcount(q)
    maxima=[0]*(n+1)
    for q in rr:
        k=n-q.count(1); maxima[k]=max(maxima[k],rootcount(q))
    assert maxima==d
    return u

if __name__=='__main__':
    src=tuple(map(int,sys.argv[1].split(',')));n=sum(src); dp=support_maxima(n);res=[budget(src,k,dp) for k in (3,4,5,6,7,8,9,10,12) if k<=n]; d={'source':src,'n':n,'by_cutoff':res}
    if '--check' in sys.argv:
        actual=exact_check(src,dp);d['enumerated_true_energy']=actual
        for r in res:assert r['twisted_energy_upper']>=actual
    print(json.dumps(d,indent=2))
