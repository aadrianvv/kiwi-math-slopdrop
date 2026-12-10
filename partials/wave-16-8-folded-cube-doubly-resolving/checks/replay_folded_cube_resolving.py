from random import Random
from itertools import product,combinations
from collections import Counter
import math
rng=Random(170817)
def delta(A,B):
 return (1 if A*B>0 else -1 if A*B<0 else 0)*min(abs(A),abs(B))
dist_tests=0
for n in range(2,31):
 for _ in range(1500):
  a,x,y=(rng.getrandbits(n) for _ in range(3));mask=(1<<n)-1
  if (x^y).bit_count()>n//2:y^=mask
  S=x^y
  A=S.bit_count()-2*((a^x)&S).bit_count()
  B=n-S.bit_count()-2*((a^x)&(mask^S)).bit_count()
  d1=(a^x).bit_count();d2=(a^y).bit_count()
  assert delta(A,B)==min(d2,n-d2)-min(d1,n-d1)
  dist_tests+=1
# Exact small sign sums, comparing the absolute-point estimates and the
# three-regime factorization independently of folded-cube distances.
point_tests=0
for s in range(1,21):
 d=Counter()
 for i in range(s+1):d[abs(2*i-s)]+=math.comb(s,i)
 assert max(d.values())*math.sqrt(s) <= 2*(2**s)
 for t in range(s,25):
  e={2*i-t:math.comb(t,i) for i in range(t+1)}
  tails=Counter()
  for i in range(s+1):
   a=2*i-s
   for b,count in e.items():
    c=delta(a,b)
    tails[c]+=count*math.comb(s,i)
    assert abs(a)==abs(c) or abs(b)==abs(c)
  assert sum(tails.values())==2**(s+t)
  point_tests+=1
# Test the close regime on sample block profiles for which the analytic
# Paley-Zygmund scale is large enough; probabilities here are exact.
profiles=0
for _ in range(54):
 b=360; k=3
 ab=rng.randint(1,3)
 As=[rng.choice([-3,-2,-1,1,2,3]) for j in range(ab)]
 Bs=[rng.randint(-k,k) for j in range(ab)]
 Uz=[rng.choice([-3,-1,1,3]) for j in range(b-ab)]
 d={0:1}
 for u in Uz:
  nd=Counter()
  for w,c in d.items():nd[w-u]+=c;nd[w+u]+=c
  d=nd
 pos=neg=0
 for z in product((-1,1),repeat=ab):
  A=sum(a*c for a,c in zip(As,z));B=sum(a*c for a,c in zip(Bs,z))
  for u,v in d.items():
   diff=delta(A,B+u)
   pos+=v*(diff>0);neg+=v*(diff<0)
 assert min(pos,neg)*48>=2**b
 profiles+=1
print(dist_tests,'folded distance identities;',point_tests,'exact sign-sum tables;',profiles,'exact block-profile witness probabilities')
