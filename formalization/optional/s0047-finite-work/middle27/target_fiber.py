"""Target-only simultaneous signed-square certificate for symmetric groups.

Usage: python target_fiber.py '8,6,4,3,2,2,1,1' '2,2,2,2,2,2,2,2,2,2,2,2,2,1'
Input rows are nonincreasing partitions. By default all class characters of the
source except the identity are *unused*. If the source is self-conjugate, the
automatically usable support is the group of even permutations.

For large degrees, call `indexed(n)` once per degree and use `price` repeatedly
with a fast target-character oracle (e.g. `two_col`). No floating-point numbers
are used in the acceptance or rejection of the certificate.
"""
import argparse
from collections import Counter
from functools import cache
from fractions import Fraction
from math import factorial,isqrt,prod
from audit27 import parts,char,square

def transpose(r):
 return tuple(sum(i>=j for i in r) for j in range(1,r[0]+1))

def dim(r):
 t=transpose(r)
 return factorial(sum(r))//prod(r[i]-j+t[j]-i-1 for i in range(len(r)) for j in range(r[i]))

def two_col(r,k,n):
 """Character of the transpose of (n−k,k), by the two consecutive subset modules."""
 f=[1]+[0]*k
 for a in r:
  for j in range(k,a-1,-1): f[j]+=f[j-a]
 return (-1)**(n-len(r)) * (f[k]-(f[k-1] if k else 0))

def indexed(n):
 """Largest memory user at high n: swap in streamed data / C++ for n>42."""
 N=factorial(n); rr=parts(n,n);inv={r:i for i,r in enumerate(rr)}
 w=[N//prod(k**m*factorial(m) for k,m in Counter(r).items()) for r in rr]
 return rr,w,[inv[square(r)] for r in rr]

def price(source,target,idx=None,yt=None):
 n=sum(source);assert n==sum(target);N=factorial(n)
 rr,w,s=idx if idx is not None else indexed(n); sc=source==transpose(source);d=dim(source)
 if yt is None:
  t=transpose(target)
  if len(t)<=2: yt=[two_col(r,t[1] if len(t)>1 else 0,n) for r in rr]
  else: yt=[char(target,r) for r in rr]
 L=min(yt[i] for i,r in enumerate(rr) if i and (not sc or (n-len(r))%2==0))
 ps=[0]*len(rr)
 for j,amount,val in zip(s,w,yt): ps[j]+=amount*val
 en=0
 for amount,v in zip(w,ps):
  q,rem=divmod(v,amount)
  assert rem==0
  en+=amount*q*q
 assert yt[0]==dim(target)
 K=d*d*(yt[0]-L)+N*L
 return {'degree':n,'self_conjugate':sc,'classes':len(rr),'dimension':d,'target_dim':yt[0],'target_floor':L,'ordinary_lower_raw':K,'ordinary_lower':str(Fraction(K,N)),'twist_energy':en,'unit_energy':str(Fraction(en,N)),'certified':K>0 and K*K>N*en,'integer_twist_cap':isqrt(en//N),'minimum_signed_floor':(K-N*isqrt(en//N)+2*N-1)//(2*N)}

def partition(s):
 r=tuple(map(int,s.split(',')));assert all(i>0 for i in r) and r==tuple(sorted(r,reverse=True));return r

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('source',type=partition);p.add_argument('target',type=partition)
 a=p.parse_args();print(price(a.source,a.target))
