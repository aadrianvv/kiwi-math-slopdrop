#!/usr/bin/env python3
"""Alphabet vectors allowed by Pach-Tardos Theorem 6 for a maximal pair with m relevant
coordinates (all relevant), r agreements.  Output: sorted (nondecreasing) vectors, one per line.
Theorem 6: prod_{i<=r} p_i >= prod_{i<=m} (p_i-1)^{1-2/p_i}   (p sorted nondecreasing).
We output a SUPERSET (tolerance 1e-9 in logarithms).  Pruning (see STATUS.md, Appendix A):
 f(y)=(1-2/y)log(y-1) is increasing on y>=2; g(y)=log y - f(y) has max at y=3 and is
 decreasing on y>=3 (checked numerically up to 2*10^5 in check_g(); asymptotically
 g(y)=(2log y +1)/y + O(log y / y^2))."""
import math,sys
f=lambda y:(1-2/y)*math.log(y-1)
g=lambda y:math.log(y)-f(y)
GMAX=g(3)
def check_g():
    assert all(g(y)<=GMAX for y in range(2,200000))
    assert all(g(y)>g(y+1) for y in range(3,200000))
    assert all(f(y)<f(y+1) for y in range(2,200000))
def boxes(m,r,minp=2):
    out=[]
    def rec(pre):
        k=len(pre)
        if k==m:
            if sum(g(y) for y in pre[:r])-sum(f(y) for y in pre[r:])>=-1e-9: out.append(tuple(pre))
            return
        x=pre[-1] if pre else minp
        while True:
            t=pre+[x]
            mar=sum(g(y) for y in t[:r])-sum(f(y) for y in t[r:])
            unf=m-len(t); ur=max(0,r-len(t)); mar+=ur*GMAX-(unf-ur)*f(x)
            if mar< -1e-9:
                if x>=3: break
            else: rec(t)
            x+=1
    rec([]); return out
if __name__=="__main__":
    check_g()
    m,r,minp=map(int,sys.argv[1:4])
    for b in boxes(m,r,minp): print(' '.join(map(str,b)))
