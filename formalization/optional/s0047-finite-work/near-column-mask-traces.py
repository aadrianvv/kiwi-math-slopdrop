#!/usr/bin/env python3
"""Check all small skew MN characters as bit-mask walks on actual labelled horizontal/vertical cell graphs.
Python-only check: no original character table, LR tableau library, or permanent assumptions.
"""
from functools import cache
from pathlib import Path
from collections import Counter
import argparse,hashlib,importlib.util,json,re
P=argparse.ArgumentParser(description=__doc__);P.add_argument('formalization',type=Path);P.add_argument('output',type=Path);A=P.parse_args()
p=Path(__file__).with_name('near-column-lr.py');s=importlib.util.spec_from_file_location('small',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);raw=(A.formalization/'KiwiLean/S0047/FiniteSources.lean').read_text();src=[tuple(map(int,re.findall(r'\d+',v))) for v in re.findall(r'\[([0-9,]+)\]',raw.split('def sourceTable')[1].split('def finiteSourceRows')[0])]
def sub(l):
 for i,x in enumerate(l):
  if i+1==len(l) or x>l[i+1]:yield l[:i]+((x-1,) if x>1 else ())+l[i+1:]
def gid(l,b):
 cells=[(i,j) for i,x in enumerate(l) for j in reversed(range(b[i] if i<len(b) else 0,x))];ix={c:i for i,c in enumerate(cells)}
 return (len(cells),tuple((p,ix[i,j-1]) for p,(i,j) in enumerate(cells) if (i,j-1) in ix),tuple((p,ix[i+1,j]) for p,(i,j) in enumerate(cells) if (i+1,j) in ix))
@cache
def steps(g):
 k,H,V=g;end=(1<<k)-1;h=dict(H);v=dict(V)
 adj=H+V;dep=H+tuple((j,i) for i,j in V);squares=tuple(sum(1<<p for p in (i,h[i],v[i],v[h[i]])) for i in h if i in v and h[i] in v and v[i] in h and h[v[i]]==v[h[i]])
 ideals=[b for b in range(end+1) if all(not(b>>i&1) or b>>j&1 for i,j in dep)];z={}
 for a in ideals:
  for b in ideals:
   if a==b or (a&b)!=b:continue
   r=a^b
   if any(r&q==q for q in squares):continue
   comp=r&(-r);old=-1
   while comp!=old:
    old=comp
    for i,j in adj:
     pair=(1<<i)|(1<<j)
     if comp&pair and (r&pair)==pair:comp|=pair
   if comp!=r:continue
   hgt=sum((r>>i&1) and (r>>j&1) for i,j in V)
   z.setdefault((a,r.bit_count()),[]).append((b,(-1)**hgt))
 return z
@cache
def char(g,a,d):
 if not d:return int(a==0)
 return sum(w*char(g,b,d[1:]) for b,w in steps(g).get((a,d[0]),()))
ds=[];total=lookup=0;paired=set();ordinary=set();selfset=set();glob=set()
for n in range(26,65):
 l=src[n-10];old={l};d=[]
 for k in range(7):
  if k:old={c for b in old for c in sub(b)}
  part=m.parts(k,k);inv={r:m.skew_inventory(l,r) for r in part};h=Counter();e=Counter()
  for b in sorted(old):
   t=gid(l,b);u=gid(l,m.tr(b));glob.add(t);h[t,u]+=1;ordinary.add((t,u));total+=1
   if b==m.tr(b):e[t]+=1;selfset.add(t)
   for r in part:
    a=char(t,(1<<k)-1,r);assert a==inv[r].get(b,0),(n,k,b,r,t,a,inv[r].get(b,0));lookup+=1
  paired|=set(h);d.append([len(old),len(h),sum(e.values()),len(e)])
 ds.append([n,d]);m.skew_inventory.cache_clear();m.strip.cache_clear()
data=sorted((g,[(r,char(g,(1<<g[0])-1,r)) for r in m.parts(g[0],g[0])]) for g in glob)
obj={'scope':'Finite truth-table audit, not a Lean theorem. Walks start at the outer diagram and stop at the specified inner diagram.','degree_range':[26,64],'removed_cells_max':6,'all_source_subshapes':total,'individual_skew_character_comparisons':lookup,'distinct_geometry_types':len(glob),'distinct_ordered_transpose_pair_types':len(paired),'distinct_types_seen_on_self_conjugate_inners':len(selfset),'total_numeric_type_columns':sum(len(z) for g,z in data),'type_character_digest':hashlib.sha256(json.dumps(data,separators=(',',':'),sort_keys=True).encode()).hexdigest(),'by_source':[{'degree':n,'layers_subshapes_pairtypes_selfsubshapes_selftypes':v} for n,v in ds]};A.output.write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n');print({k:v for k,v in obj.items() if not isinstance(v,(list,dict))},flush=True)
