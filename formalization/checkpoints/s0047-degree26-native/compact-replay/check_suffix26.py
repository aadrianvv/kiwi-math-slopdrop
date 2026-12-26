#!/usr/bin/env python3
"""Verify the independently pinned 876-file proof plan, or replay every module.
No shell/network helpers, generated axioms, native_decide or private binaries.
Pass --plan-only to verify sources before spending compiler time."""
import argparse,hashlib,json,os,re,subprocess
from pathlib import Path
assert __debug__,'do not use -O'
h=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
for k in ['formalization','overlay','saxl','tau']:p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--objects',type=Path);p.add_argument('--plan-only',action='store_true');p.add_argument('--kernel',action='store_true');p.add_argument('--fresh-kernel',action='store_true')
p.add_argument('--write-source-manifest',type=Path,help=argparse.SUPPRESS)
a=p.parse_args();formal,overlay,saxl,tau=[Path(x).resolve() for x in [a.formalization,a.overlay,a.saxl,a.tau]]
if str(formal)==str(overlay):p.error('distinct source overlay required')
if a.plan_only and (a.kernel or a.fresh_kernel):p.error('source-only plan cannot kernel-recheck')
if not a.plan_only and not a.objects:p.error('use a separate --objects directory')
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read(p):return json.loads(Path(p).read_bytes())
target='KiwiLean.S0047.Finite26SuffixJoin'
names='KiwiLean/S0047/'
core=read(h/'complement-manifest.json')
smods={names+k+'.lean':v for k,v in core['source_blobs'].items()}
thin={names+k+'.lean':v for k,v in [('FiniteSixOffPredicate','0d9740c257591d2687cb128f19d318927b850d89'),('FiniteAtlas26Data','f7d35a955fb5518592bd7409c9fec52c6ca4f4e1'),('FiniteOffPrefix','15ecaf9bc7400eba6b92e3b5ab008b68e63be8d3')]}
original=read(h/'reconstruct-manifest.json')
snapshot=(h/'complement-closure.json');trusted=read(snapshot) if snapshot.is_file() else {}
if not trusted and not a.write_source_manifest:raise RuntimeError('missing frozen source plan')
sx={row['path']:row['ported_sha256'] for name in ['SAXL-PORT','CONTRACTION-PORT'] for row in read(formal/'optional/s0047-split-square'/(name+'.json'))['files']}
tx={r:v['ported'] for name in ['TAUCETI-PORT','TAUCETI-LR-PORT'] for r,v in read(formal/'optional/s0047-finite-work'/(name+'.json'))['files'].items()}
done={};visiting=set();order=[];inventory={}
def visit(mod):
 if mod in done:return
 if mod in visiting:raise RuntimeError('import cycle '+mod)
 r=mod.replace('.','/')+'.lean';visiting.add(mod)
 if r in smods:rt,kind,fn,expect=overlay,'suffix',git,smods[r]
 elif r in thin:rt,kind,fn,expect=overlay,'thin',git,thin[r]
 elif r in original:rt,kind,fn,expect=overlay,'original_overlay',sha,original[r]
 elif mod.startswith('OAI.'):rt,kind,fn,expect=saxl,'OAI',sha,sx[r]
 elif mod.startswith('TauCeti.'):rt,kind,fn,expect=tau,'TauCeti',sha,tx[r]
 elif mod.startswith('KiwiLean.'):rt,kind,fn,expect=formal,'canonical',git,trusted.get('files',{}).get(r,{}).get('checksum')
 else:visiting.discard(mod);return
 src=rt/r;b=src.read_bytes();ck=fn(b)
 if expect is not None and expect!=ck:raise RuntimeError('source checksum mismatch '+r)
 if kind=='canonical' and expect is None and not a.write_source_manifest:raise RuntimeError('unbound canonical source '+r)
 if r.startswith(names) and r.removeprefix(names).split('.')[0] in core['prefix_blobs']:assert ck==core['prefix_blobs'][r.removeprefix(names).split('.')[0]]
 deps=[]
 for line in re.findall(r'^[ \t]*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)',re.sub(r'/\-[\s\S]*?\-/','',b.decode()),re.M):
  deps+=re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*",line.split('--',1)[0])
 for dep in deps:visit(dep)
 done[mod]=(r,src,rt,deps,sha(b));visiting.remove(mod);order.append(mod)
 inventory[r]={'type':kind,'checksum':ck}
visit(target)
from collections import Counter
cnt=dict(sorted(Counter(v['type'] for v in inventory.values()).items()))
scope={'format':1,'canonical_pin':'901802aa44bd2666f1bb168f94a367f88b36299f','qualified_endpoint':'KiwiLean.S0047.FiniteAtlas26.NativeSuffixJoin.degree_26_optimal','counts':cnt,'files':dict(sorted(inventory.items()))}
if a.write_source_manifest:
 if a.write_source_manifest.is_file() and read(a.write_source_manifest)!=scope:raise FileExistsError(a.write_source_manifest)
 a.write_source_manifest.write_text(json.dumps(scope,indent=2,sort_keys=True)+'\n')
if trusted:assert trusted==scope,'source inventory mismatch'
assert len(done)==876 and cnt['suffix']==195
print('Exact input plan',cnt,'total',len(done),flush=True)
if a.plan_only:raise SystemExit
out=a.objects.resolve();out.mkdir(parents=True,exist_ok=True)
assert all(out!=r and r not in out.parents for r in [overlay,formal,saxl,tau]),'use a separate object directory'
def lake_info(*cmd):return subprocess.check_output(['lake','env',*cmd],cwd=formal,text=True).strip()
env=os.environ.copy();env['LEAN_PATH']=str(out)+os.pathsep+lake_info('printenv','LEAN_PATH');lean=lake_info('sh','-c','command -v lean');version=subprocess.check_output([lean,'--version'],cwd=formal,text=True).strip();assert re.search(r'\b4\.35\.0\b',version),version
env['PATH']=str(Path(lean).parent)+os.pathsep+env.get('PATH','');release=sha((formal/'lake-manifest.json').read_bytes());finger={};built=0
for mod in order:
 r,src,rt,deps,s=done[mod];ole=(out/r).with_suffix('.olean');rec=ole.with_suffix('.receipt.json');ole.parent.mkdir(parents=True,exist_ok=True)
 sig={'source_sha256':s,'imports':{d:finger[d] for d in deps if d in finger},'lean':version,'lake_manifest_sha256':release};key=sha(json.dumps(sig,sort_keys=True).encode());old=read(rec) if rec.is_file() else {}
 if ole.is_file() and old.get('signature')==sig and old.get('olean_sha256')==sha(ole.read_bytes()):finger[mod]=key;continue
 print('CHECK',mod,flush=True);subprocess.run([lean,'-j1','-M4200','-DwarningAsError=true','--error=hasSorry','-R',str(rt),'-o',str(ole),str(src)],cwd=formal,env=env,check=True)
 tmp=rec.with_suffix('.tmp');tmp.write_text(json.dumps({'signature':sig,'olean_sha256':sha(ole.read_bytes())},sort_keys=True)+'\n');tmp.replace(rec);finger[mod]=key;built+=1
# Printing is not an axiom check by itself: reject every nonstandard dependency.
decl='KiwiLean.S0047.FiniteAtlas26.NativeSuffixJoin.degree_26_optimal'
audit=subprocess.run([lean,'--stdin','-j1','-M4200','-DwarningAsError=true','--error=hasSorry'],cwd=formal,env=env,input='import '+target+'\n#print axioms '+decl+'\n',text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True)
print(audit.stdout.strip(),flush=True)
mat=re.search(r"'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]",audit.stdout)
if mat:
 used={v.strip() for v in mat[1].split(',') if v.strip()};allowed={'propext','Classical.choice','Quot.sound'}
 if not used<=allowed:raise RuntimeError('Nonstandard axiom dependencies: '+str(sorted(used-allowed)))
elif not re.search(r"'" +re.escape(decl)+r"' does not depend on any axioms",audit.stdout):
 raise RuntimeError('Missing axiom report for literal degree-26 endpoint')
print('Degree-26 endpoint passed full native source replay:',target,';',built,'rebuilt,',len(order),'verified input receipts.',flush=True)
if a.kernel or a.fresh_kernel:
 kernel=lake_info('sh','-c','command -v leanchecker');subprocess.run([kernel,'--verbose']+(['--fresh'] if a.fresh_kernel else [])+[target],cwd=formal,env=env,check=True)
