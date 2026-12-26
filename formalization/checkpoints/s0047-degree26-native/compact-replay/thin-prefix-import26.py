#!/usr/bin/env python3
"""Optional source-compatible slicing of the precise upstream atlas dependency.
Never modifies a checkout unless used deliberately with --apply to a separate overlay.
All seven published certificate files and all 16 tree providers remain byte-identical.
The original declaration, including its qualified constant, is unchanged."""
import argparse,pathlib,re,hashlib
p=argparse.ArgumentParser();p.add_argument('formalization',type=pathlib.Path);p.add_argument('overlay',type=pathlib.Path);p.add_argument('--apply',action='store_true');p.add_argument('--saxl',type=pathlib.Path);p.add_argument('--tau',type=pathlib.Path);a=p.parse_args()
r=pathlib.Path('KiwiLean/S0047'); bas=a.formalization/r; out=a.overlay/r
off=(bas/'FiniteOffPrefix.lean').read_text();data=(bas/'FiniteAtlas26Data.lean').read_text()
orig=re.search(r'^def sixOffCheck\b[\s\S]*?\n\n(?=theorem narrow_of_six_off)',off,re.M)
assert orig and off.count('def sixOffCheck')==1
imp='import KiwiLean.S0047.FiniteSixOffPredicate\n'
needle='import KiwiLean.S0047.FiniteOffPrefix\n';assert data.count(needle)==1
leaf='import KiwiLean.S0047.RimRows\n\n/-! The finite strip filter is useful in numerical atlas certificates, independently\nof any theorem about the regions that it skips. -/\nnamespace KiwiLean.S0047.FiniteCore\nnoncomputable section\n\n'+orig[0]+'end\nend KiwiLean.S0047.FiniteCore\n'
mods={'FiniteSixOffPredicate':leaf,'FiniteOffPrefix':imp+off.replace(orig[0],''),'FiniteAtlas26Data':data.replace(needle,imp)}
def git(t):b=t.encode();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert git(off)=='e2bcd666125531f94f3ddb3e641bd11f03bbddb0' and git(data)=='e0ff486662988cbe2529c4065496c762919e5c9e', 'expected pinned degree-26 source files'
for m,t in mods.items():
 print(m,git(t))
 if a.apply:
  out.mkdir(parents=True,exist_ok=True)
  dest=out/(m+'.lean')
  if dest.exists() and dest.read_text()!=t:raise FileExistsError(dest)
  if not dest.exists():dest.write_text(t)
assert orig[0] in mods['FiniteSixOffPredicate'] and orig[0] not in mods['FiniteOffPrefix'] and data.split('\n',2)[-1]==mods['FiniteAtlas26Data'].split('\n',2)[-1]
roots=[a.overlay,a.formalization,a.formalization/'vendor/openai-polar-products',a.formalization/'vendor/anthropic-lrr-gaussian',a.formalization/'.lake/schoenflies',*[x for x in (a.saxl,a.tau) if x is not None]]
def closure(targets,use):
 seen=set()
 def visit(n):
  if n in seen:return
  rel=pathlib.Path(n.replace('.','/')+'.lean')
  if use and n.rsplit('.',1)[0]=='KiwiLean.S0047' and n.rsplit('.',1)[-1] in mods:t=mods[n.rsplit('.',1)[-1]]
  else:
   rs=roots
   if n in ('KiwiLean.S0047.FiniteAtlas26Data','KiwiLean.S0047.FiniteOffPrefix','KiwiLean.S0047.FiniteSixOffPredicate'):rs=roots[1:]
   src=next((x/rel for x in rs if (x/rel).is_file()),None)
   if not src:return
   t=src.read_text()
  seen.add(n)
  for m in re.findall(r'^[ \t]*(?:(?:public|private|meta)\s+)*import\s+([A-Za-z0-9._]+)',re.sub(r'/\-[\s\S]*?\-/','',t),re.M):visit(m)
 for x in targets:visit('KiwiLean.S0047.'+x)
 return seen
prefix=['FiniteAtlas26Block'+str(i) for i in range(7)]
for targets in (prefix,['Finite26SuffixJoin']):
 old=closure(targets,False); new=closure(targets,True)
 print('full-input' if a.saxl is not None and a.tau is not None else 'project-only',targets[0],len(old),'->',len(new),'removed',len(old-new),'added',len(new-old),sorted(new-old)[:4])
