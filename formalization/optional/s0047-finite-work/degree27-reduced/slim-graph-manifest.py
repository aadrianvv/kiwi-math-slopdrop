"""Recompute exact old and reduced source cones without invoking Lean. Provides both
Kiwi S0047-local and whole-project counts, including the pinned external Lean packages."""
import argparse,hashlib,json,gzip,re
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--root',action='append',type=Path,required=True);a.add_argument('--objects',type=Path,required=True);a.add_argument('--out',type=Path,required=True);o=a.parse_args()
def sha(b):return hashlib.sha256(b).hexdigest()
cache={}
def dep(n):
 if n in cache:return cache[n]
 rel=Path(n.replace('.','/'));p=next((x/rel.with_suffix('.lean') for x in o.root if (x/rel.with_suffix('.lean')).is_file()),None)
 if p is None:cache[n]=None;return
 raw=p.read_bytes();s=re.sub(r'/\-.*?\-/', '',raw.decode(),flags=re.S);ix=[]
 for l in s.splitlines():
  m=re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$",l)
  if m:ix+=re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*(?:\.[A-Za-z0-9_']+)*",m.group(1).split('--')[0])
 deps={};cone={n}
 for t in ix:
  v=dep(t);deps[t]=('canonical:'+v[1] if v else 'external')
  if v:cone.update(v[0])
 sig={'source':sha(raw),'imports':deps};key=sha(json.dumps(sig,sort_keys=True).encode())
 obj=(o.objects/rel).with_suffix('.olean');rec=obj.with_suffix('.receipt.json');hit=False
 if obj.is_file() and rec.is_file():
  hit=json.loads(rec.read_text())==sig and (not re.search(r'^module\s*$',raw.decode(),re.M) or all(obj.with_name(obj.name+v).is_file() for v in ['.server','.private']))
 cache[n]=cone,key,sig,hit
 return cache[n]
old=dep('KiwiLean.S0047.Middle27SparseComplete')[0];new=dep('KiwiLean.S0047.Middle27OriginalComplete')[0]
def counts(s):
 return dict(total=len(s),exactAtCensus=sum(cache[x][3] for x in s),cold=sum(not cache[x][3] for x in s))
labels={}; allScope={}
for l,s in [('original',old),('reduced',new),('shared',old & new),('onlyOriginal',old-new),('onlyReduced',new-old)]:
 labels[l]=counts({x for x in s if x.startswith('KiwiLean.S0047.')});allScope[l]=counts(s)
data={'scope':'Static exact source/import comparison and existing artifact-signature census, not a proof of degree 27. The smaller target uses genuine original Specht sectors and the same OptimalSplitSource conclusion.','s0047':labels,'allLocal':allScope,'mathlib':'External mathlib as pinned by the repository.','nodes':{x:{'key':cache[x][1],**cache[x][2],'original':x in old,'reduced':x in new,'receiptAndObjectExist':cache[x][3]} for x in sorted(old|new)}}
with gzip.GzipFile(str(o.out),'wb',mtime=0) as f:f.write(json.dumps(data,sort_keys=True,separators=(',',':')).encode())
print('S0047',labels,'ALL',allScope)
