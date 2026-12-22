# Uniform alphabet k: compare best unbalanced ball pair (radii i,i+1 on t+2i+1 coords) with max_s mu(F_s^t)^2 (exact rationals).
# Expected output for k>=3: no lines except "done" (k=2 lines are an artefact of truncating i at 40, where F_i still increases).
from fractions import Fraction as Fr
from math import comb
def tail(m,s,p): return sum(comb(m,j)*p**j*(1-p)**(m-j) for j in range(s,m+1))
for k in [2,3,4,5]:
  p=Fr(1,k)
  for t in range(1,30):
    F=[tail(t+2*i,t+i,p) for i in range(0,40)]
    best=max(f*f for f in F)
    U=[tail(t+2*i+1,t+i+1,p)*tail(t+2*i+1,t+i,p) for i in range(0,40)]
    bu=max(U)
    if bu>=best: print("k",k,"t",t,"unequal beats/ties",float(bu/best))
print("done")
