#!/usr/bin/env python3
"""Independent small-tableau check of all LR restriction rows used by the near-column formula.
Uses lexicographic row-reading order and true weak-horizontal / strict-vertical comparisons;
does not evaluate any symmetric-group character. Optional comparison with near-column-lr.py.
"""
from functools import cache
from pathlib import Path
from collections import Counter
import argparse,hashlib,importlib.util,json,re
P=argparse.ArgumentParser(description=__doc__);P.add_argument('formalization',type=Path);P.add_argument('output',type=Path);P.add_argument('--compare',action='store_true');A=P.parse_args()
raw=(A.formalization/'KiwiLean/S0047/FiniteSources.lean').read_text();src=[tuple(map(int,re.findall(r'\d+',v))) for v in re.findall(r'\[([0-9,]+)\]',raw.split('def sourceTable')[1].split('def finiteSourceRows')[0])]
if A.compare:
 s=importlib.util.spec_from_file_location('mn',Path(__file__).with_name('near-column-lr.py'));mn=importlib.util.module_from_spec(s);s.loader.exec_module(mn)
def subshapes(l):
 for i,x in enumerate(l):
  if i+1==len(l) or x>l[i+1]:yield l[:i]+((x-1,) if x>1 else ())+l[i+1:]
def shape_id(l,b):
 cells=[(i,j) for i,x in enumerate(l) for j in reversed(range(b[i] if i<len(b) else 0,x))];m=len(cells);idx={c:i for i,c in enumerate(cells)}
 # Weak row readings run downward in value; column readings strictly upward in value.
 h=sum(1<<p for p,(i,j) in enumerate(cells) if (i,j-1) in idx)
 v=tuple((p,idx[i+1,j]) for p,(i,j) in enumerate(cells) if (i+1,j) in idx)
 return (m,h,v)
@cache
def words(m):
 w=[((),())]
 for j in range(m):
  nxt=[]
  for prefix,b in w:
   for c in range(len(b)+1):
    if c and c<len(b) and b[c-1]==b[c]:continue
    a=list(b)
    if c==len(b):a.append(1)
    else:a[c]+=1
    nxt.append((prefix+(c,),tuple(a)))
  w=nxt
 assert [1,1,2,4,10,26,76][m]==len(w)
 return w
@cache
def count(sig):
 m,h,v=sig
 return dict(Counter(d for w,d in words(m) if all(not(h&(1<<i)) or w[i]>=w[i+1] for i in range(m-1)) and all(w[i]<w[j] for i,j in v)))
types=[set() for _ in range(7)];totals=Counter();ds=[]
for n in range(26,65):
 l=src[n-10];old={l};d=[]
 for m in range(7):
  if m:old={c for b in old for c in subshapes(b)}
  if A.compare:reference=mn.lr(l,m);assert set(reference)==old
  for b in sorted(old):
   sig=shape_id(l,b);types[m].add(sig);a=count(sig);assert a
   if A.compare:assert a==reference[b],(n,m,b,a,reference[b])
  totals[m]+=len(old);d.append(len(old))
 ds.append([n,d])
 if A.compare:mn.lr.cache_clear();mn.skew_inventory.cache_clear();mn.strip.cache_clear()
# Compress identical multiplicity vectors also when the underlying neighbour comparisons differ.
allsh=[];distinct=[]
for m,ss in enumerate(types):
 rows=[]
 for t in sorted(ss): rows.append((t,sorted(count(t).items())))
 allsh.append(rows);distinct.append(len({tuple(sorted(count(t).items())) for t in ss}))
b=json.dumps(allsh,separators=(',',':'),sort_keys=True).encode()
obj={'checked_degrees':[26,64],'removed_cells_by_layer':[0,1,2,3,4,5,6],'sources_by_n_and_layer':ds,'skew_shape_instances':[totals[i] for i in range(7)],'precomputed_lattice_words':[len(words(i)) for i in range(7)],'unique_shapes_up_to_indexed_local_tests':list(map(len,types)),'distinct_LR_multiplicity_vectors':distinct,'type_coefficients_sha256':hashlib.sha256(b).hexdigest(),'source_table_sha256':hashlib.sha256(raw.encode()).hexdigest(),'independently_compared_with_skew_murnaghan_nakayama_Sm_transform':A.compare,'scope':'Every LR restriction row used by the near-column finite test; numerical, not a Lean theorem.'}
A.output.write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n');print({k:v for k,v in obj.items() if isinstance(v,list) and len(v)==7},flush=True)
