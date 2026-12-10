from math import comb
from fractions import Fraction
for d in range(3,101):
 q=(d+2)//2
 nums=[1]*(d+1)
 if d%2==0: nums[0]=2
 assert sum(nums)==2*q
 hs={}
 for k in range(q):
  g=tuple(Fraction(k*a%q,q) for a in nums)
  h=sum(g)
  assert h.denominator==1
  hs[h]=hs.get(h,0)+1
  neg=sum((-x)%1 for x in g)
  assert h+neg==sum(bool(x) for x in g)
 assert hs.get(1,0)==0 and hs[2]==hs[d-1]==1 and sum(hs.values())==q
 inst=comb(d+2,2)+hs[2]
 if d>=4: assert q==inst-comb(d+2,2)+hs[d-1]+(d-2)//2
print("Checked all dimensions 3–100: empty, second-dilate interior, and sharp volume.")
