#!/usr/bin/env python3
"""A separate one-sided certificate for both true exchange signs at transposed
near-row targets. The small-block signed trace uses untwisted FS=+1; the
competing trace needs only an upper bound on distinct-odd conjugacy classes."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial
from pathlib import Path
import argparse, hashlib, importlib.util, json, re
ap=argparse.ArgumentParser()
ap.add_argument('--formalization',type=Path,required=True)
ap.add_argument('--output',type=Path,required=True)
ap.add_argument('--cross-check',action='store_true',help='check all 897 lower bounds against independently computed ranks and 46 untwisted traces against all original conjugacy classes')
a=ap.parse_args()
f=Path(__file__).with_name('near-column-lr.py')
s=importlib.util.spec_from_file_location('small',f);small=importlib.util.module_from_spec(s);s.loader.exec_module(small)
data=(a.formalization/'KiwiLean/S0047/FiniteSources.lean').read_text()
sources=[tuple(map(int,re.findall(r'\d+',v))) for v in re.findall(r'\[([0-9,]+)\]',data.split('def sourceTable')[1].split('def finiteSourceRows')[0])]
@cache
def untwisted_block(l,nu):
 k=sum(nu)
 v=sum(small.weight(g)*small.char(nu,g)*sum(small.skew_inventory(l,small.square(g)).values()) for g in small.parts(k,k))
 assert v%factorial(k)==0
 return v//factorial(k)
@cache
def vertical_tags(tail):
 k=sum(tail)
 return [(p,(-1)**(k-m)) for m in range(k+1) for p in small.parts(m,m) if small.vstrip(tail,p)]
def trace(l,t):
 return sum(sg*untwisted_block(l,p) for p,sg in vertical_tags(t))
@cache
def subsets(univ):
 return tuple(tuple(sorted(r,reverse=True)) for k in range(len(univ)+1) for r in combinations(univ,k))
@cache
def cuts(m,b):
 return tuple(g for g in subsets(b) if sum(g)==m)
@cache
def split_char(t,b):
 return sum(sg*sum(small.char(p,g) for g in cuts(sum(p),b)) for p,sg in vertical_tags(t))
@cache
def gate(t):
 # Even infeasible small-cycle subsets are retained: this is an upper bound.
 return max(abs(split_char(t,b)) for b in subsets(tuple(range(1,sum(t)+1,2))))
stats=[];records=[]
for n in range(26,65):
 l=sources[n-10]; vals=[]
 for k in (4,5,6):
  layer=[]
  for t in small.parts(k,k):
   T=trace(l,t);C=gate(t);row={'degree':n,'tail':t,'transposed_target':small.tr((n-k,)+t),'T_untransposed':T,'distinct_odd_cap':C,'margin':abs(T)-C}
   if a.cross_check:
    sym,alt,ord0,_=small.solve(l,row['transposed_target'])
    assert 2*min(sym,alt)>=row['margin']
    if n in (26,27):
     old=sum(small.weight(z)*small.char(l,small.square(z))*small.char((n-k,)+t,z) for z in small.parts(n,n))
     assert old==factorial(n)*T
   layer.append(row);records.append(row)
  vals.append({'depth':k,'passes':sum(v['margin']>0 for v in layer),'total':len(layer),'min_margin':min(v['margin'] for v in layer)})
 stats.append({'degree':n,'layers':vals})
 small.skew_inventory.cache_clear();small.strip.cache_clear();small.lr.cache_clear();small.induced.cache_clear();small.kr.cache_clear();small.adams.cache_clear();small.char.cache_clear();untwisted_block.cache_clear()
l=sources[17];t=(13,);T=trace(l,t);C=gate(t)
n=27;allc=small.parts(n,n);sp=[z for z in allc if len(set(z))==len(z) and all(j%2 for j in z)]
direct=sum(small.weight(z)*small.char(l,small.square(z))*small.char((14,13),z) for z in allc)
assert direct%factorial(n)==0 and direct//factorial(n)==T==2067
true=max(abs(small.char((14,13),z)) for z in sp)
assert true==1 and T>C
q={'actual_source_sha256':hashlib.sha256(data.encode()).hexdigest(),'scope':'Finite exact-arithmetic audit of the analytic gate; mathematical associator and class reductions are not claimed kernel-checked.',
   'independent_true_rank_comparisons':(897 if a.cross_check else 0),'independent_full_class_untwisted_trace_comparisons':(46 if a.cross_check else 0),'total':len(records),'passes':sum(r['margin']>0 for r in records),'minimum_margin':min(r['margin'] for r in records),'maximum_distinct_odd_cap':max(r['distinct_odd_cap'] for r in records),'degree_depth_census':stats,'selected_rows':records,
   'degree27_half_width':{'target':[2]*13+[1],'opposite_target':[14,13],'untransposed_twist':T,'cap_all_small_odd_subsets':C,'cap_actual_14_split_classes':true,'split_types':len(sp),'full_class_crosscheck':direct//factorial(n)}}
a.output.write_text(json.dumps(q,sort_keys=True,indent=2)+'\n')
print(q['total'],q['passes'],q['minimum_margin'],q['maximum_distinct_odd_cap'],q['degree27_half_width'])
