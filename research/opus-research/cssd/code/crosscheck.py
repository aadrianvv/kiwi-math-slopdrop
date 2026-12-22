# Cross-check the C++ covering-radius program (mu) against the exact group formula for lattice simplices
# (formula (4) of research/css-weighted-simplex-covering/COLLINEAR.md, implemented in simplex.py),
# and against known values.
import random
from fractions import Fraction as Fr
from simplex import group, interior_points, mu_simplex
from cmu import prep, mu_batch, mu_c
known=[([(-1,-1),(1,0),(0,1)],1),([(0,0),(1,0),(0,1)],2),([(-1,0),(1,0),(0,0),(0,4)],Fr(3,4)),
       ([(1,0,0),(0,1,0),(-1,-1,0),(0,0,4)],Fr(5,4)),([(0,0),(3,0),(0,3),(3,3)],Fr(1,3)),
       ([(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1)],Fr(3,2)),
       ([(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(-2,-1,-1,-1)],2),
       ([(-1,0,0),(1,0,0),(0,-1,0),(0,1,0),(0,0,-1),(0,0,1)],Fr(3,2))]
print("known values ok:",all(mu_c(p)==e for p,e in known))
random.seed(7); cnt=0; ins=[]; exp=[]
while cnt<300:
    d=random.choice([2,3,3,4])
    V=[tuple(random.randint(-3,3) for _ in range(d)) for _ in range(d+1)]
    info=group(V)
    if info is None or info[0]>60: continue
    if not interior_points(V,info[0],info[1]): continue
    exp.append(mu_simplex(V,info)[0]); ins.append(prep(V)); cnt+=1
got=[]
for i in range(0,len(ins),50): got+=mu_batch(ins[i:i+50])
bad=[(i,a,b) for i,(a,b) in enumerate(zip(exp,got)) if a!=b]
print(len(exp),"random simplices compared with the exact group formula; mismatches:",len(bad))
