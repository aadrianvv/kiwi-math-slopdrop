"""Exact degree-27 signed-square certificate, reading 336 of 3,010 target values.

Run next to target_fiber.py, with its audit27.py dependency. No floating point,
no calls to a source character evaluator, and no external inputs. The optional
independent check uses true rim-hook characters only on the chosen targets.
"""
from collections import Counter,defaultdict
from math import factorial,isqrt
from target_fiber import indexed,two_col,dim,char
import hashlib,json,sys

CUTOFF=51501356673821010807561171901440000

def data(check=False):
 n=27;N=factorial(27); src=(8,6,4,3,2,2,1,1); d=dim(src); target=(2,)*13+(1,); dt=dim(target); rr,w,s=indexed(27); D=[isqrt(N//a) for a in w]; prices=[a*D[j]**2 for a,j in zip(w,s)]; T=[i for i in range(len(rr)) if (D[i]>25194 and (n-len(rr[i]))%2==0) or prices[i]>=CUTOFF]; st=set(T);Q=defaultdict(int);E=0;bad=0; vals=[]
 for i in T:
  r=rr[i];v=two_col(r,13,27)
  if check:assert v==char(target,r)
  assert (n-len(r))%2 or v>=-25194
  Q[s[i]]+=w[i]*v;E+=w[i]*v*v;vals.append([r,v])
 # Off the stored set, each even class has sqrt(centralizer)<=25194 by construction.
 assert all(D[i]<=25194 for i in range(len(rr)) if i not in st and(n-len(rr[i]))%2==0)
 K=d*d*(dt+25194)-25194*N; F=sum(D[j]*abs(q) for j,q in Q.items()); U=sum(prices[i] for i in range(len(rr)) if i not in st); margin=(K-F)**2-U*(N-E);assert K>F and margin>0
 digest=lambda v:hashlib.sha256(json.dumps(v,separators=(',',':')).encode()).hexdigest()
 return rr,w,s,D,T,dict(Q),{'n':n,'source':src,'target':target,'group_order':N,'source_dimension':d,'target_dimension':dt,'class_count':len(rr),'retained_count':len(T),'retained_square_images':len(Q),'floor':-25194,'price_cutoff':CUTOFF,'ordinary_floor_raw':K,'cancelled_charge_raw':F,'unread_source_square_energy_upper':U,'retained_target_energy':E,'remaining_target_energy':N-E,'strict_squared_margin':margin,'target_values_sha256':digest(vals),'square_fibre_sums_sha256':digest([[rr[j],Q[j]] for j in sorted(Q)]),'minimum_signed_floor':(K-F-isqrt(U*(N-E))+2*N-1)//(2*N)}

if __name__=='__main__':print(json.dumps(data('--check' in sys.argv)[-1],indent=2))
