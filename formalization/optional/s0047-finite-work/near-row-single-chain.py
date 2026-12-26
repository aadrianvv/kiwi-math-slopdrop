#!/usr/bin/env python3
"""One physical untransposed square trace; no degree-n class table for the source.
The original transposed source signs cost at most the distinct-odd Frobenius
column bound on the unique short terminal. No empirical fitting or float work.
Optional full-size comparison validates all selected degrees and target classes."""
from pathlib import Path
from math import factorial, isqrt, prod
from functools import cache
from itertools import chain,combinations
import json,sys,re,hashlib,importlib.util,argparse
ap=argparse.ArgumentParser();ap.add_argument('--formalization',type=Path,required=True);ap.add_argument('--degrees',default='26-64');ap.add_argument('--max-depth',type=int,default=10);ap.add_argument('--full-check',action='store_true');ap.add_argument('--target-check',action='store_true');ap.add_argument('--output',type=Path,required=True);a=ap.parse_args()
m=importlib.util.spec_from_file_location('short_rims',Path(__file__).with_name('near-column-lr.py'));M=importlib.util.module_from_spec(m);m.loader.exec_module(M)
PART=(a.formalization/'KiwiLean/S0047/FiniteSources.lean').read_bytes();s=PART.decode().split('def sourceTable')[1].split('def finiteSourceRows')[0];sources=[tuple(map(int,re.findall(r'\d+',v))) for v in re.findall(r'\[([0-9,]+)\]',s)]
def ran(t):
 if '-' in t:
  b,c=map(int,t.split('-'));return range(b,c+1)
 return (int(t),)
@cache
def chain_sum(l,r):
 if not r:return 1
 return sum(h*chain_sum(v,r[1:]) for v,h in M.strip(l,r[0]))
@cache
def mean(l,p):
 k=sum(p);v=sum(M.weight(z)*M.char(p,z)*chain_sum(l,M.square(z)) for z in M.parts(k,k));assert not v%factorial(k);return v//factorial(k)
@cache
def tags(t):return tuple((s,1 if (sum(t)-m)%2==0 else -1) for m in range(sum(t)+1) for s in M.parts(m,m) if M.vstrip(t,s))
def fullsplit(m):return len(set(m))==len(m) and all(j%2 for j in m)
@cache
def exactSmallCap(q):
 if q<=6:return 1
 # Universal small-terminal bound by genuine column orthogonality.
 return isqrt(prod(range(1,q+1,2)))
rows=[];bills=[]
for n in chain.from_iterable(map(ran,a.degrees.split(','))):
 l=sources[n-10]; bill=[];original=M.parts(n,n) if a.full_check or a.target_check else ();extra={}
 for k in range(4,min(a.max_depth,n//2)+1):
  whole=passed=0;worst=None
  for t in M.parts(k,k):
   p=(n-k,)+t; K=min(k,t[0]+len(t)-1);C=exactSmallCap(K);T=sum(sg*mean(l,s) for s,sg in tags(t));margin=abs(T)-C
   if a.full_check:
    old=sum(M.weight(z)*M.char(l,M.square(z))*M.char(p,z) for z in original);assert factorial(n)*T==old,(n,k,t,T,old)
   if a.target_check or a.full_check:
    exact=max(abs(M.char(p,z)) for z in original if fullsplit(z));assert exact<=C
    extra={'verified_max_split_class':exact}
   rows.append({'degree':n,'tail':t,'row_hook':K,'untransposed_twist':T,'cap':C,'twice_min_lower':margin,**extra});whole+=1;passed+=int(margin>0);worst=margin if worst is None else min(worst,margin)
  bill.append([k,passed,whole,worst]);
 bills.append({'degree':n,'by_depth':bill});print(n,bill,flush=True)
 chain_sum.cache_clear();mean.cache_clear();M.strip.cache_clear();M.char.cache_clear()
res={'source_sha256':hashlib.sha256(PART).hexdigest(),'scope':'Exact ordinary integer audit + paper bound for transposed target. Not a complete degree or new placement.','rows':rows,'degree_summary':bills,'target_split_exhaustive':a.target_check or a.full_check,'full_Sn_row_comparison':a.full_check,'total':len(rows),'passed':sum(v['twice_min_lower']>0 for v in rows)};a.output.write_text(json.dumps(res,separators=(',',':'),sort_keys=True)+'\n');print('summary',res['total'],res['passed'])
