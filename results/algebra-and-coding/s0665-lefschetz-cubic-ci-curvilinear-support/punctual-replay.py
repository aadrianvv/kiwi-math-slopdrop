from itertools import permutations
from math import comb
for k in (2,3):
    C=1 if k==2 else 3
    for j in (1,2):
        for h in ([5,6,7] if (k,j)==(2,2) else [6]):
            B=[0,1,k] if j==1 else [0,1,2,3,4,h]
            p=7-2*j
            def coeff(n):
                return sum(comb(p,r)*comb(p-r,s)*C**r*2**s
                           for r in range(p+1) for s in range(p-r+1) if k*r+s==n)
            det=0
            for v in permutations(B):
                z=(-1)**sum(a>b for i,a in enumerate(v) for b in v[i+1:])
                for a,b in zip(B,v): z*=coeff(9-a-b)
                det+=z
            print(k,j,h,det)
