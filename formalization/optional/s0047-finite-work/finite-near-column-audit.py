#!/usr/bin/env python3
"""Verification supplement for the 39 prescribed finite sources, not a claim about arbitrary multiplicities.
Reads near-row-single-chain.py's raw JSON. Compares every fallback in its actual split columns,
then selected small-block trace values with the original complete group character sums.
"""
from pathlib import Path
from itertools import chain,combinations
from functools import cache
from math import factorial,prod
import importlib.util,json,re,hashlib,argparse
ap=argparse.ArgumentParser();ap.add_argument('--formalization',type=Path,required=True);ap.add_argument('--raw',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
D=Path(__file__).parent;spec=importlib.util.spec_from_file_location('rims',D/'near-column-lr.py');M=importlib.util.module_from_spec(spec);spec.loader.exec_module(M)
raw=args.raw.read_bytes();data=json.loads(raw);source=(args.formalization/'KiwiLean/S0047/FiniteSources.lean').read_bytes();assert hashlib.sha256(source).hexdigest()==data['source_sha256'];ss=source.decode().split('def sourceTable')[1].split('def finiteSourceRows')[0];sources=[tuple(map(int,re.findall(r'\d+',v))) for v in re.findall(r'\[([0-9,]+)\]',ss)]
def split(n,cap):
 if not n: yield ();return
 for j in range(1,min(cap,n)+1,2):
  for l in split(n-j,j-2):yield (j,)+l
@cache
def packed(n,q):
 return max((prod(sum(c[i:])//r for i,r in enumerate(c)),c) for size in range((q+1)//2+1)
    for c in combinations(range(q if q%2 else q-1,0,-2),size) if sum(c)<=n)
rows=data['rows'];expected={(n,p) for n in range(26,65) for k in range(4,14) for p in M.parts(k,k)};assert {(r['degree'],tuple(r['tail'])) for r in rows}==expected and len(rows)==len(expected)==14274
fallback=[];direct=[];passed=0;worst=None
for r in rows:
 n=r['degree'];t=tuple(r['tail']);p=(n-sum(t),)+t
 C,c=packed(n,r['row_hook']);margin=abs(r['untransposed_twist'])-C;assert margin>0;worst=margin if worst is None else min(worst,margin)
 if r['twice_min_lower']<=0:
  vals=[[list(c),M.char(p,c)] for c in split(n,n)];assert len(vals)>0
  cap=max(abs(w) for _,w in vals);mar=abs(r['untransposed_twist'])-cap;assert mar>0;fallback.append(dict(degree=n,tail=t,characterValuesOnAllSplitClasses=vals,exactCap=cap,improvedMargin=mar))
 passed+=1
 if n in [26,27] and (sum(t)==13 and t in ((13,),(1,)*13,(5,3,2,2,1),(3,3,2,2,2,1)) or sum(t)==6 and t in ((6,),(3,2,1),(1,)*6)):
  classes=M.parts(n,n);l=sources[n-10];total=sum(M.weight(z)*M.char(l,M.square(z))*M.char(p,z) for z in classes);T=r['untransposed_twist'];assert total==factorial(n)*T
  direct.append(dict(degree=n,tail=t,classes=len(classes),rawNumerator=total,signedDifference=T))
assert len(fallback)==11 and len(direct)==14 and passed==len(expected)
record={'sourceSHA256':data['source_sha256'],'rawAuditSHA256':hashlib.sha256(raw).hexdigest(),'scope':'Finite integer cross-check. Not a complete native Lean certificate, a complete degree, or independent ranking placements.','degrees':[26,64],'boxesBelowFirstRow':[4,13],'targetOrientation':'Final positive occurrences concern the transpose of the near-row diagram; the recorded signedDifference is tested on the near-row diagram itself.','tested':len(rows),'strictQuietBoundPassed':data['passed'],'allFallbacksPassed':len(fallback),'strictPositiveFinal':passed,'packedRimBoundAlonePasses':passed,'minimumPackedMargin':worst,'terminalSubsetBounds':[[n,q,cap,list(c)] for n in range(26,65) for q in range(1,14) for cap,c in [packed(n,q)]],'fallbacks':fallback,'directComparisons':direct}
args.output.write_text(json.dumps(record,sort_keys=True,separators=(',',':'))+'\n');print({k:v for k,v in record.items() if isinstance(v,int)},'direct checked',len(direct))
