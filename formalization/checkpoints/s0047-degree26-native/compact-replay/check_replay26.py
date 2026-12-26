#!/usr/bin/env python3
"""Plan or strictly replay the compact degree-26 certificate, without editing a checkout.
Requires the repository's pinned Lean and mathlib installation for actual checking (not planning).
The numerical checkpoint is not a degree proof until the last named endpoint passes.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess
if not __debug__:raise SystemExit('Run the checker without -O.')
p=argparse.ArgumentParser(description=__doc__)
for x in ['formalization','overlay','saxl','tau']:p.add_argument('--'+x,type=Path,required=True)
p.add_argument('--objects',type=Path);p.add_argument('--plan-only',action='store_true');p.add_argument('--kernel',action='store_true',help='replay the endpoint declarations against their imports');p.add_argument('--fresh-kernel',action='store_true',help='replay all transitive declarations in a fresh kernel environment; may be costly')
a=p.parse_args();formal=a.formalization.resolve();overlay=a.overlay.resolve();saxl=a.saxl.resolve();tau=a.tau.resolve();here=Path(__file__).resolve().parent
if a.plan_only and (a.kernel or a.fresh_kernel):p.error('kernel rechecking requires an actual replay')
if not a.plan_only and a.objects is None:p.error('choose a dedicated --objects directory')
target='KiwiLean.S0047.Finite26CompactOptimal'
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
man=read(here/'reconstruct-manifest.json');assert read(overlay/'MANIFEST.json')==man
canon=read(here/'canonical-source-blobs.json')['blobs']
saxhash={row['path']:row['ported_sha256'] for name in ['SAXL-PORT','CONTRACTION-PORT'] for row in read(formal/'optional/s0047-split-square'/(name+'.json'))['files']}
tauhash={rel:val['ported'] for name in ['TAUCETI-PORT','TAUCETI-LR-PORT'] for rel,val in read(formal/'optional/s0047-finite-work'/(name+'.json'))['files'].items()}
done={};visiting=set();order=[]
def visit(mod):
 if mod in done:return
 if mod in visiting:raise ValueError('import cycle: '+mod)
 visiting.add(mod);r=mod.replace('.','/')+'.lean'
 if r in man:root,expected=overlay,man[r]
 elif mod.startswith('OAI.'):root,expected=saxl,saxhash[r]
 elif mod.startswith('TauCeti.'):root,expected=tau,tauhash[r]
 elif mod.startswith('KiwiLean.'):root,expected=formal,None
 else:visiting.remove(mod);return
 src=root/r;b=src.read_bytes();s=sha(b)
 if root==formal and canon.get(r)!=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest():raise ValueError('canonical git-blob mismatch: '+r)
 if expected is not None and s!=expected:raise ValueError('source-hash mismatch: '+r)
 body=re.sub(r'/\-.*?\-/','',b.decode(),flags=re.S)
 deps=[]
 for imp in re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)',body,re.M):
  deps.extend(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*",imp.split('--',1)[0]))
 for dep in deps:visit(dep)
 done[mod]=(r,src,root,deps,s);visiting.remove(mod);order.append(mod)
visit(target)
counts=[sum(r in man for r,*_ in done.values()),sum(mod.startswith('KiwiLean.') and r not in man for mod,(r,*_) in done.items()),sum(mod.startswith('OAI.') for mod in done),sum(mod.startswith('TauCeti.') for mod in done)]
print('Dependency-bound plan:',*counts,'modules (generated, canonical Kiwi, OAI, TauCeti).',flush=True)
assert counts[0]==len(man) and sum(counts)==len(order) and counts[1]==len(canon)
if a.plan_only:raise SystemExit
out=a.objects.resolve();out.mkdir(parents=True,exist_ok=True)
assert all(out!=r and r not in out.parents for r in [overlay,formal,saxl,tau]),'use a separate object directory'
def lake_info(*cmd):return subprocess.check_output(['lake','env',*cmd],cwd=formal,text=True).strip()
env=os.environ.copy();env['LEAN_PATH']=str(out)+os.pathsep+lake_info('printenv','LEAN_PATH');lean=lake_info('sh','-c','command -v lean');version=subprocess.check_output([lean,'--version'],cwd=formal,text=True).strip();assert re.search(r'\b4\.35\.0\b',version),version
env['PATH']=str(Path(lean).parent)+os.pathsep+env.get('PATH','')  # leanchecker locates its sysroot by invoking lean
release=sha((formal/'lake-manifest.json').read_bytes());finger={};built=0
for mod in order:
 r,src,root,deps,s=done[mod];ole=(out/r).with_suffix('.olean');rec=ole.with_suffix('.receipt.json');ole.parent.mkdir(parents=True,exist_ok=True)
 sig={'source_sha256':s,'imports':{d:finger[d] for d in deps if d in finger},'lean':version,'lake_manifest_sha256':release};key=sha(json.dumps(sig,sort_keys=True).encode());old=read(rec) if rec.is_file() else {}
 if ole.is_file() and old.get('signature')==sig and old.get('olean_sha256')==sha(ole.read_bytes()):finger[mod]=key;continue
 print('CHECK',mod,flush=True);subprocess.run([lean,'-j1','-M4200','-DwarningAsError=true','--error=hasSorry','-R',str(root),'-o',str(ole),str(src)],cwd=formal,env=env,check=True)
 t=rec.with_suffix('.tmp');t.write_text(json.dumps({'signature':sig,'olean_sha256':sha(ole.read_bytes())},sort_keys=True)+'\n');t.replace(rec);finger[mod]=key;built+=1
print('Native endpoint replay complete:',target,';',built,'rebuilt,',len(order),'verified input receipts.',flush=True)
if a.kernel or a.fresh_kernel:
 kernel=lake_info('sh','-c','command -v leanchecker');check=[kernel,'--verbose']+(['--fresh'] if a.fresh_kernel else [])+[target];subprocess.run(check,cwd=formal,env=env,check=True)
