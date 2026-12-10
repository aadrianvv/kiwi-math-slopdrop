#!/usr/bin/env python3
"""Independent small-degree check using source product, not Gauss/F_j."""
from subprocess import check_output
from pathlib import Path
import sys
p=Path(__file__).with_name("analytic-andrews-finite.py")
lines=check_output([sys.executable,str(p),"--all"],text=True).splitlines()[2:]
witnesses=[tuple(map(int,v.split())) for v in lines]
witnesses={m:(n,c) for m,n,c in witnesses if 5<=m<=209}
N=max(n for n,c in witnesses.values())
f=[1]+[0]*N
a={m:0 for m in witnesses}
for j in range(N//2,-1,-1):
    for d in (2*j+2,2*j+4):
        for i in range(N,d-1,-1):
            f[i]-=f[i-d]
    d=2*j+1
    for _ in range(2):
        for i in range(d,N+1):
            f[i]+=f[i-d]
    for m,(n,c) in witnesses.items():
        r=n-m*d
        if r>=0:
            a[m]+=f[r]
assert all(a[m]==c<0 for m,(n,c) in witnesses.items())
print(f"Directly from the source infinite-product factors, independently verified {len(a)} witness coefficients through degree {N}.")
