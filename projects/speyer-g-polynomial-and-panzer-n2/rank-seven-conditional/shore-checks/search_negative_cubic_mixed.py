"""Look for a negative cubic deletion-contraction correction, not a negative g coefficient."""
from itertools import combinations
from verify_cubic_mixed_beta import ranks, calculate_from_ranks
import random

def gf2_ranks(vs):
    spans=[{0}]
    R=[0]
    for v in vs:
        new=[S if v in S else S|{a^v for a in S} for S in spans]
        R += [r+(v not in S) for S,r in zip(spans,R)]
        spans += new
    return R

def connected(R):
    E=len(R)-1
    if E<2:return False
    return not any(R[s]+R[E^s]==R[E] for s in range(1,E,2))

def run(kind, size, samples, rnd):
    tested=0;best=None
    for _ in range(samples):
        if kind=='graphic':
            ground=list(combinations(range(size),2))
            n=rnd.randint(size+2,min(len(ground)-1,size+8))
            es=rnd.sample(ground,n+1)
            RR=ranks(size,es)
        else:
            ground=range(1,1<<size)
            n=rnd.randint(size+3,min(len(ground)-1,size+8))
            es=rnd.sample(ground,n+1)
            RR=gf2_ranks(es)
        L=1<<n
        N=RR[:L];K=[r-1 for r in RR[L:]]
        if RR[-1]!=N[-1] or not connected(N) or not connected(K):continue
        d=calculate_from_ranks(N,K)
        tested+=1
        if best is None or d<best:best=d
        if d<0:
            print(kind,size,n,es,'cubic correction',d,flush=True)
            return True
    print(kind,size,'checked',tested,'min',best,flush=True)
    return False

if __name__=='__main__':
    rnd=random.Random(778913)
    for size in (5,6,7,8):
        if run('graphic',size,160,rnd):break
    for size in (4,5,6,7):
        if run('binary',size,160,rnd):break
