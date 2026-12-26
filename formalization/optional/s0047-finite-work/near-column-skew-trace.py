#!/usr/bin/env python3
"""Direct restricted skew-trace/orthogonality audit; no LR coefficients, Kronecker or Adams scalar products.
The 897 small-layer targets are priced by unitriangular Pieri only. The optional degree-27 two-column
edge uses the difference of the two consecutive signed subset permutation characters, not a depth-13 census.
"""
from functools import cache
from pathlib import Path
from math import factorial
import argparse,hashlib,importlib.util,json,re
P=argparse.ArgumentParser(description=__doc__);P.add_argument('formalization',type=Path);P.add_argument('output',type=Path);P.add_argument('--compare',action='store_true');A=P.parse_args()
p=Path(__file__).with_name('near-column-lr.py');s=importlib.util.spec_from_file_location('small',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
hashit=lambda b:hashlib.sha256(b).hexdigest()
raw=(A.formalization/'KiwiLean/S0047/FiniteSources.lean').read_text();src=[tuple(map(int,re.findall(r'\d+',v))) for v in re.findall(r'\[([0-9,]+)\]',raw.split('def sourceTable')[1].split('def finiteSourceRows')[0])]
def eps(b):return (-1)**((sum(b)-sum(v>i for i,v in enumerate(b)))//2)
@cache
def coeffs(l,d):
 x=m.skew_inventory(l,d);xx=m.skew_inventory(l,m.square(d));return (sum(t*x.get(m.tr(b),0) for b,t in x.items()),sum(t*eps(b) for b,t in xx.items() if m.tr(b)==b),sum(abs(t) for b,t in xx.items() if m.tr(b)==b))
@cache
def induced(l,eta):
 n=sum(eta);o=t=u=0
 for d in m.parts(n,n):
  a,b,c=coeffs(l,d);wt=m.weight(d)*m.char(eta,d);o+=wt*a;t+=wt*b;u+=abs(wt)*c
 den=factorial(n);assert o%den==t%den==0
 f=m.char(eta,(1,)*n);cap=f*sum(v for b,v in m.skew_inventory(l,(1,)*n).items() if m.tr(b)==b)
 a=o//den;b=t//den;c=u//den;assert cap>=c>=abs(b)
 if A.compare and n<=6:assert (a,b)==m.induced(l,eta)[:2]
 return a,b,c,cap
@cache
def tri(l,v):
 z=sum(v);o,t,c,cap=induced(l,m.tr(v))
 for k in range(z):
  for a in m.parts(k,k):
   if len(a)<=len(v) and all(ti>=(a[j] if j<len(a) else 0)>=(v[j+1] if j+1<len(v) else 0) for j,ti in enumerate(v)):
    a0,b0,c0,h0=tri(l,a);o-=a0;t-=b0;c+=c0;cap+=h0
 assert cap>=c>=abs(t) and (o+t)%2==0
 return o,t,c,cap
rows=[];ds=[]
for n in range(26,65):
 l=src[n-10];vals=[];layers=[]
 for k in (4,5,6):
  rs=[]
  for tail in m.parts(k,k):
   o,t,c,h=tri(l,tail);assert o>h;rs.append([o-c,o-h])
   target=m.tr((n-k,)+tail);p,q=(o+t)//2,(o-t)//2
   if A.compare:assert (p,q,o)==m.solve(l,target)[:3]
   vals.append([target,p,q,c,h])
  layers.append({'depth':k,'targets':len(rs),'min_ordinary_minus_direct_unsigned_cap':min(v[0] for v in rs),'min_ordinary_minus_crude_dimension_path_cap':min(v[1] for v in rs)})
 rows.append([n,vals]);ds.append([n,layers]);m.lr.cache_clear();m.skew_inventory.cache_clear();m.strip.cache_clear();m.induced.cache_clear();coeffs.cache_clear();induced.cache_clear();tri.cache_clear()
# The two-column edge has a one-row tail. Summing the successive tails telescopes.
l=src[17];v12=induced(l,(1,)*12);v13=induced(l,(1,)*13);o=v13[0]-v12[0];t=v13[1]-v12[1];c=v13[2]+v12[2];h=v13[3]+v12[3]
assert (o+t)//2==22705 and (o-t)//2==22660 and o>c
q={'degrees':ds,'small_layer_targets':sum(len(v) for n,v in rows),'overlap_with_independent_LR_Pieri_calculation':A.compare,'detailed_small_layer_sha256':hashit(json.dumps(rows,sort_keys=True,separators=(',',':')).encode()),'n27_two_column':{'small_blocks':{'12':v12,'13':v13},'ordinary':o,'twisted':t,'uncancelled_direct_twist_cap':c,'crude_dimension_path_cap':h,'symmetric':(o+t)//2,'alternating':(o-t)//2},'source_table_sha256':hashit(raw.encode()),'scope':'Exact numerical audit and native-proof roadmap; not a new fully checked degree theorem.'}
A.output.write_text(json.dumps(q,sort_keys=True,indent=2)+'\n');print(q['small_layer_targets'],q['n27_two_column'],flush=True)
