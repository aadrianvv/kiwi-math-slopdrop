#!/usr/bin/env python3
"""Offline strict verifier for the released planar ellipse and directional-equality theorems.

Reads only literal .lean sources, the pinned Git object and the declarative portions
of the XTT port recipe; no Markdown is executed. All builds go under --stage, never
into a checkout. Library dependencies must already be built on the pinned toolchain.
"""
from pathlib import Path
import argparse, ast, collections, datetime, fcntl, hashlib, json, os, re, subprocess, sys

XTT='35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5'
MATH='56a005855ea17e0b0958f73ec801ae140b0a1679'
LEAN='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
FLAGS=['-j1','-DwarningAsError=true','--error=hasSorry']
AX={'propext','Classical.choice','Quot.sound'}
sha=lambda b:hashlib.sha256(b).hexdigest()
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
def require(x,why):
    if not x: raise SystemExit(why)
def capture(*args,cwd=None): return subprocess.check_output(args,cwd=cwd)

def unescape_tables(doc):
    code=re.search(r'^```python\n(.*?)\n```$',doc,re.M|re.S);require(code,'missing pinned recipe')
    q={}
    for node in ast.parse(code[1]).body:
        if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in ('checks','extra','rename'):
            q[node.targets[0].id]=ast.literal_eval(node.value)
    require(set(q)=={'checks','extra','rename'},'incomplete recipe tables');return q

def port(path,b,q):
    if path not in q['checks']:return b
    old,new=q['checks'][path];require(sha(b)==old,'upstream source does not match pin: '+path)
    t=re.sub(r'(?m)^([ \t]*)letI\b',r'\1let',b.decode())
    for a,z in q['rename'].items():t=re.sub(r'\b'+re.escape(a)+r'\b',lambda _:z,t)
    for e in ('(K.isCompact.union L.isCompact).totallyBounded','hc.totallyBounded'):
        t=t.replace('totallyBounded_convexHull _ '+e,'totallyBounded_convexHull.mpr '+e)
    ls=t.splitlines(keepends=True)
    for i,j,changed in reversed(q['extra'].get(path,[])):ls[i:j]=changed
    b=''.join(ls).encode();require(sha(b)==new,'adapted source does not match pin: '+path);return b

def write_once(p,b):
    require(p.resolve().is_relative_to(S),'unsafe staging path: '+str(p))
    if p.exists():require(p.is_file() and p.read_bytes()==b,'staging conflict: '+str(p))
    else:p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)

def audits(log):
    return {n:set(w.strip() for w in xs.split(',')) for n,xs in re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]$",log,re.M)}

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--formalization',required=True,type=Path,help='Kiwi formalization/ directory')
p.add_argument('--xtt',required=True,type=Path,help='local XTT Git checkout containing the pinned commit')
p.add_argument('--stage',required=True,type=Path,help='empty or already matching staging directory outside both checkouts')
g=p.add_mutually_exclusive_group();g.add_argument('--check',metavar='MODULE',help='check only one named dependency-ready source');g.add_argument('--all',action='store_true',help='strict sequential build of every missing module plus the combined audit');g.add_argument('--audit',action='store_true',help='run the independent combined axiom query only if the entire strict closure is ready')
p.add_argument('--status',action='store_true',help='list ready modules without compiling');p.add_argument('--lock',type=Path,help='shared compiler slot lock (required for compilation)')
a=p.parse_args();F=a.formalization.resolve();X=a.xtt.resolve();S=a.stage.resolve();O=F/'optional/s0004-ellipse-bridge';I=F/'optional/s0004-ellipse-iid';sr=S/'src';out=S/'out';logs=S/'logs';att=S/'attest'
require(not any(x.is_relative_to(y) or y.is_relative_to(x) for x,y in [(S,F),(S,X)]),'staging directory must be disjoint from both checkouts')
for d in (sr,out,logs,att): require(d.resolve().is_relative_to(S),'unsafe stage');d.mkdir(parents=True,exist_ok=True)
manifest=(O/'S0004-FULL-CLOSURE.json').read_bytes();M=json.loads(manifest);rows=M['modules'];require(M['mathlib_revision']==MATH and M['external_XTT_licensed_source_revision']==XTT and M['root']=='S0004ProbScopeAudit','unexpected manifest pins');require(collections.Counter(r['root'] for r in rows)=={'xtt':45,'iid':10,'bridge':31,'project':19},'unexpected dependency scope');rules=unescape_tables((O/'XTT-4.35-PORT.md').read_text());pkgs=json.loads((F/'lake-manifest.json').read_text())['packages'];require(any(t['name']=='mathlib' and t['rev']==MATH for t in pkgs),'wrong Kiwi mathlib pin');require(capture('git','rev-parse',XTT+'^{commit}',cwd=X).decode().strip()==XTT,'wrong XTT revision');license=capture('git','show',XTT+':LICENSE',cwd=X);require(license==(O/'XTT-LICENSE.md').read_bytes(),'license/pin mismatch');write_once(S/'XTT-LICENSE',license)
roots={'iid':I,'bridge':O,'project':F};names={r['module'] for r in rows};require(len(names)==len(rows),'duplicate module name');seen=set();lookup={};imports={}
for r in rows:
    n=r['module'];require(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*',n),'invalid module name')
    rel=n.replace('.','/')+'.lean';require(r['source']==rel,'inconsistent module source path: '+n)
    if r['root']=='xtt':b=port(rel,capture('git','show',XTT+':'+rel,cwd=X),rules)
    else:b=(roots[r['root']]/rel).read_bytes()
    require(sha(b)==r['source_sha256'],'source hash mismatch: '+n);write_once(sr/rel,b)
    ds=re.findall(r'^(?:(?:public|private|meta) )?import\s+([^\s]+)',b.decode(),re.M)
    require(all(x in names or x.startswith(('Mathlib.','Lean.','Std.','Batteries.')) for x in ds),'external import omitted: '+n)
    ins=[d for d in ds if d in names];require(ins==r['internal_imports'] and set(ins)<=seen,'order or import mismatch: '+n)
    seen.add(n);lookup[n]=r;imports[n]=ins
closure=set()
def visit(n):
    if n not in closure:
        closure.add(n)
        for d in imports[n]:visit(d)
visit(M['root']);require(closure==names,'manifest has disconnected or missing rows')
qfile=O/'S0004KernelEndpointAudit.lean';qb=qfile.read_bytes();require(sha(qb)=='6710f7e1d6b79a6d6dc7aaa1bcf4234ebf62e0cb1088a136dc4e30d31ab68159','wrong independent audit source');write_once(sr/qfile.name,qb)
# The release's historical evidence is for inspection; it is never trusted as
# a successful local compile. Only this stage's dependency-bound receipts count.
write_once(S/'expected-sources.json',json.dumps({n:r['source_sha256'] for n,r in lookup.items()},indent=2).encode()+b'\n');good={}
def ob(n):return out/(n.replace('.','/')+'.olean')
for n,r in lookup.items():
    p=att/(n+'.json');o=ob(n)
    if not(p.is_file() and o.is_file() and all(d in good for d in imports[n])):continue
    rec=json.loads(p.read_bytes());ld=rec.get('log_file','');l=logs/ld
    if ld and l.resolve().is_relative_to(logs) and l.is_file() and rec.get('strict_flags')==FLAGS and rec.get('lean_commit')==LEAN and rec.get('mathlib')==MATH and rec.get('xtt')==XTT and rec.get('exit')==0 and rec.get('source_sha256')==r['source_sha256'] and rec.get('log_sha256')==sha(l.read_bytes()) and rec.get('object_sha256')==sha(o.read_bytes()) and rec.get('dependency_objects')=={d:good[d] for d in imports[n]}:good[n]=rec['object_sha256']
print(f'{len(rows)} exact source modules staged; {len(good)} strict receipts valid here.',flush=True)
if a.status:print('ready: '+', '.join(n for n in lookup if n not in good and all(d in good for d in imports[n])))
if not(a.check or a.audit or a.all):sys.exit(0)
require(a.lock is not None,'supply --lock for compiler use');ver=capture('lean','--version').decode().strip();require('version 4.35.0,' in ver and LEAN in ver,'wrong Lean executable: '+ver)
math=F/'.lake/packages/mathlib';require(capture('git','rev-parse','HEAD',cwd=math).decode().strip()==MATH,'built mathlib checkout is not the release pin')
# Deliberately exclude all project build directories and inherited LEAN_PATH.
# Only this clean stage and the pinned Lake package build roots can supply inputs.
paths=[out]
# This closure uses mathlib and its pinned transitive packages, not unrelated
# libraries elsewhere in the larger Kiwi project.
mathpkgs=json.loads((math/'lake-manifest.json').read_text())['packages'];projectpin={z['name']:z['rev'] for z in pkgs}
for pkg in [{'name':'mathlib','rev':MATH},*mathpkgs]:
    require(projectpin.get(pkg['name'])==pkg['rev'],'mathlib package pin mismatch: '+pkg['name'])
    z=F/'.lake/packages'/pkg['name'];require(capture('git','rev-parse','HEAD',cwd=z).decode().strip()==pkg['rev'],'wrong package checkout: '+pkg['name']);z=z/'.lake/build/lib/lean';
    if z.is_dir():paths.append(z)
env=dict(os.environ);env['LEAN_PATH']=':'.join(str(z) for z in paths);require((math/'.lake/build/lib/lean/Mathlib').is_dir(),'mathlib cache missing')

def compile_one(n):
    final=n=='KernelEndpointAudit';r=None if final else lookup[n];ds=[M['root']] if final else imports[n]
    require(all(d in good for d in ds),'missing strict dependencies: '+', '.join(d for d in ds if d not in good));
    if not final and n in good:return
    rel=qfile.name if final else r['source'];source=qb if final else (sr/rel).read_bytes();want=set(re.findall(r'^#print axioms ([\w.]+)$',source.decode(),re.M)) if final or n==M['root'] else set()
    if final:cmd=['lean',*FLAGS,rel]
    else:
        o=ob(n);require(o.resolve().is_relative_to(out),'unsafe object path');o.parent.mkdir(parents=True,exist_ok=True);cmd=['lean',*FLAGS,'-o',str(o),rel]
    with a.lock.open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX);start=now();log=logs/(n+'.'+start.replace(':','-')+'.log');print('checking '+n,flush=True)
        with log.open('wb') as f:rc=subprocess.run(cmd,cwd=sr,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
    output=log.read_text();rec=dict(module=n,source_sha256=sha(source),strict_flags=FLAGS,lean_commit=LEAN,mathlib=MATH,xtt=XTT,started_utc=start,finished_utc=now(),exit=rc,log_file=log.name,log_sha256=sha(log.read_bytes()),dependency_objects={d:good[d] for d in ds})
    if rc:print(output);sys.exit(rc)
    if want:
        actual=audits(output);require(set(actual)==want and all(v==AX for v in actual.values()),'incomplete or nonstandard axiom trace: '+n);print(output.rstrip())
    if not final:rec['object_sha256']=sha(ob(n).read_bytes());good[n]=rec['object_sha256']
    (att/(n+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
if a.all:
    for n in lookup:compile_one(n)
    compile_one('KernelEndpointAudit')
elif a.audit:compile_one('KernelEndpointAudit')
else:require(a.check in lookup,'unknown manifest module');compile_one(a.check)
