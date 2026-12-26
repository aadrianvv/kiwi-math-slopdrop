#!/usr/bin/env python3
"""Verify all 39 prescribed middle degrees via two inversions of the small-rank restriction formula.
   python audit-near-column.py formalization expected-full-spectrum.json output-summary.json
The comparison is against exact ordinary/twisted sums on every original S_n class for
23 actual targets in each of degrees 37 and 39; these are not input to either solver.
"""
import argparse,hashlib,importlib.util,json,re
from functools import cache
from pathlib import Path
P=argparse.ArgumentParser(description=__doc__);P.add_argument('formalization',type=Path);P.add_argument('expected',type=Path);P.add_argument('output',type=Path);a=P.parse_args()
spec=importlib.util.spec_from_file_location('small_layer',Path(__file__).with_name('near-column-lr.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def hashit(b):return hashlib.sha256(b).hexdigest()
raw=(a.formalization/'KiwiLean/S0047/FiniteSources.lean').read_text();src=[tuple(map(int,re.findall(r'\d+',v))) for v in re.findall(r'\[([0-9,]+)\]',raw.split('def sourceTable')[1].split('def finiteSourceRows')[0])]
@cache
def tri(source,tail):
 size=sum(tail);n=sum(source);assert n>=2*size
 ordinary,twist,_=m.induced(source,m.tr(tail))
 for z in range(size):
  for v in m.parts(z,z):
   if len(v)>len(tail):continue
   if all(a>=(v[i] if i<len(v) else 0)>=(tail[i+1] if i+1<len(tail) else 0) for i,a in enumerate(tail)):
    o,t=tri(source,v);ordinary-=o;twist-=t
 return ordinary,twist
fixtures=json.loads(a.expected.read_text());expected={(r['n'],tuple(r['target_rows'])):(r['symmetric'],r['alternating']) for r in fixtures['checks']};seen={};ds=[];rows=[]
for n in range(26,65):
 source=src[n-10];assert sum(source)==n and m.tr(source)==source;layers=[];one=[]
 for k in (4,5,6):
  vls=[]
  for tail in m.parts(k,k):
   target=m.tr((n-k,)+tail);p,q,o,b=m.solve(source,target);t=p-q
   assert tri(source,tail)==(o,t) and o>b>=abs(t)
   if (n,target) in expected:
    assert expected[(n,target)]==(p,q);seen[(n,target)]=(p,q)
   vls.append((o-b,p,q));one.append((target,p,q,o,b))
  layers.append({'k':k,'targets':len(vls),'minimum_ordinary_minus_sign_free_cap':min(t[0] for t in vls),'minimum_signed_multiplicity':min(min(t[1:]) for t in vls)})
 ds.append({'n':n,'source':source,'layers':layers});rows.append((n,one));m.skew_inventory.cache_clear();m.lr.cache_clear();m.induced.cache_clear();m.strip.cache_clear();tri.cache_clear()
assert expected==seen and len(seen)==46
by=json.dumps(rows,separators=(',',':'),sort_keys=True).encode();d={'degrees':ds,'computed_target_count':sum(len(z) for _,z in rows),'ordered_detailed_coefficients_sha256':hashit(by),'compared_with_full_original_symmetric_group_character_sums':len(seen),'all_unitriangular_Pieri_equals_Bernstein':True,'minimum_sign_free_margin':min(s['minimum_ordinary_minus_sign_free_cap'] for D in ds for s in D['layers']),'source_table_sha256':hashit(raw.encode()),'scope':'Exact small-layer calculation; not a new fully checked Lean theorem.'};a.output.write_text(json.dumps(d,sort_keys=True,indent=2)+'\n');print(d['computed_target_count'],len(seen),d['minimum_sign_free_margin'],d['ordered_detailed_coefficients_sha256'])
