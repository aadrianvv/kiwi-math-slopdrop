#!/usr/bin/env python3
"""Project only the verbatim source-check declarations from the seven pinned Work prefixes.
The full degree still imports the exact, unmodified public blocks for their target proofs."""
from pathlib import Path
import argparse,hashlib,json,re
p=argparse.ArgumentParser();p.add_argument('formal',type=Path);p.add_argument('overlay',type=Path);p.add_argument('manifest',type=Path);a=p.parse_args()
r=a.formal/'KiwiLean/S0047';o=a.overlay/'KiwiLean/S0047';m=json.loads(a.manifest.read_bytes());N='Finite26Suffix';NS='FiniteAtlas26.NativeSourcePrefix'
def gb(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
used=[]
for i in range(7):
 n='FiniteAtlas26Block'+str(i);raw=(r/(n+'.lean')).read_bytes();assert gb(raw)==m['prefix_blobs'][n];s=raw.decode()
 deps=[x for x in re.findall(r'^import (KiwiLean\.S0047\.\w+)$',s,re.M) if 'Tree' in x or x.endswith('.FiniteAtlas26Data')]
 out=[]
 for d in re.split(r'(?=^(?:(?:private |noncomputable )?(?:theorem|def|abbrev|instance|lemma)|#print|end)\b)',s,flags=re.M):
  d=d.strip()
  if re.match(r'^def rows\d+\b',d) or re.match(r'^theorem src\d+\b',d):
   out.append(d);q=re.match(r'^theorem src(\d+)\b',d)
   if q:used.append(int(q[1]))
 pre=''.join('import '+x+'\n' for x in deps)+'\nnamespace KiwiLean.S0047.'+NS+'\nopen OAI.Saxl\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n\n'
 content=pre+'\n\n'.join(out)+'\n\nend\nend KiwiLean.S0047.'+NS+'\n';f=N+'UpstreamSource'+str(i);(o/(f+'.lean')).write_text(content);m['source_blobs'][f]=gb(content.encode())
assert used==list(range(62)),used
p=o/(N+'PhysicalSource.lean');s=p.read_text()
for i in range(7):
 akey='import KiwiLean.S0047.FiniteAtlas26Block'+str(i)+'\n';bkey='import KiwiLean.S0047.'+N+'UpstreamSource'+str(i)+'\n';assert s.count(akey)==1;s=s.replace(akey,bkey)
s=s.replace('open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset FiniteCore\n','open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset FiniteCore NativeSourcePrefix\n')
# Make the equality robust to definitional closure without a redundant tactic.
old='''  unfold sourceCheck sourceHint NativeSuffix.sourceFor
  rw [←Compact.direct_agrees]
  rfl'''
new='''  calc
    sourceCheck = NativeSuffix.sourceFor directEndpoint := rfl
    _ = NativeSuffix.sourceFor NativeChars.directEndpoint := congrArg NativeSuffix.sourceFor Compact.direct_agrees.symm'''
assert s.count(old)==1;s=s.replace(old,new);p.write_text(s);m['source_blobs'][N+'PhysicalSource']=gb(s.encode())
m['source_first']['upstream_source_projections']={'files':7,'original_source_groups':len(used),'upstream_blocks_modified':0}
a.manifest.write_text(json.dumps(m,indent=2,sort_keys=True)+'\n');print('Projected exactly 62 original src declarations from 7 immutable files; original target proofs unchanged.')
