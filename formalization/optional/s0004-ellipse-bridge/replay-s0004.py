#!/usr/bin/env python3
"""Stage the pinned ellipse source closure, or strict-check precisely one ready module.

Run under the Kiwi project's Lean 4.35.0 environment (e.g. lake env python3 ...).
Never fetches the network, edits a checkout, or launches a bulk build.
"""
import argparse, ast, datetime, fcntl, hashlib, json, os, re, subprocess, sys
from pathlib import Path

XTT = '35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5'
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
STRICT_FLAGS = ['-j1', '-DwarningAsError=true', '--error=hasSorry']
sha = lambda b: hashlib.sha256(b).hexdigest()
utc = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
def fail(msg):
    raise SystemExit(msg)
def checked(cond,msg):
    if not cond: fail(msg)
def clean(rel):
    q=Path(rel)
    checked(not q.is_absolute() and '..' not in q.parts and '\x00' not in rel, 'invalid relative path: '+rel)
    return q
def run(*a, cwd=None):
    return subprocess.check_output(a,cwd=cwd)
def write_new(path,b):
    checked(path.resolve().is_relative_to(S),'write outside the staging directory: '+str(path))
    if path.exists():
        checked(path.is_file() and path.read_bytes()==b,'staging conflict: '+str(path))
    else:
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(b)

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--formalization',required=True,type=Path,help='Kiwi formalization checkout')
ap.add_argument('--xtt',required=True,type=Path,help='local XTT Git repository containing the pinned revision')
ap.add_argument('--stage',required=True,type=Path,help='isolated writable scratch directory, outside both checkouts')
ap.add_argument('--check',metavar='MODULE',help='check only this module; fail if an earlier strict receipt is absent')
ap.add_argument('--lock',type=Path,help='shared compiler lock; required for --check')
ap.add_argument('--audit',action='store_true',help='import and #print the literal global theorem after its strict closure')
ap.add_argument('--status',action='store_true',help='also list the next ready modules')
a=ap.parse_args();F=a.formalization.resolve();X=a.xtt.resolve();S=a.stage.resolve()
checked(not S.is_relative_to(F) and not S.is_relative_to(X) and not F.is_relative_to(S) and not X.is_relative_to(S),'choose a disjoint staging directory')
checked(not(a.check and a.audit),'choose one operation')
O=F/'optional/s0004-ellipse-bridge';I=F/'optional/s0004-ellipse-iid';sr=S/'src';out=S/'out';logs=S/'logs';attest=S/'attest'
for p in (sr,out,logs,attest):
    checked(p.resolve().is_relative_to(S),'unsafe staging subdirectory: '+str(p));p.mkdir(parents=True,exist_ok=True)
pkgs=json.loads((F/'lake-manifest.json').read_text())['packages']
checked(any(p.get('name')=='mathlib' and p.get('rev')==MATHLIB for p in pkgs),'wrong Kiwi mathlib pin')
checked(run('git','rev-parse',XTT+'^{commit}',cwd=X).decode().strip()==XTT,'wrong XTT revision')
recipe=(O/'XTT-4.35-PORT.md').read_text();code=re.search(r'^\x60\x60\x60python\n(.*?)\n\x60\x60\x60$',recipe,re.M|re.S)
checked(code,'missing recipe')
literals={}
for node in ast.parse(code[1]).body:
    if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in ('checks','extra','rename'):
        literals[node.targets[0].id]=ast.literal_eval(node.value)
checked(set(literals)=={'checks','extra','rename'},'recipe tables missing; no executable code is loaded')
checks,extra,renames=(literals[k] for k in ('checks','extra','rename'))
def port(rel,raw):
    if rel not in checks:return raw
    old,new=checks[rel];checked(sha(raw)==old,'wrong upstream source '+rel)
    t=re.sub(r'(?m)^([ \t]*)letI\b',r'\1let',raw.decode())
    for oldn,newn in renames.items(): t=re.sub(r'\b'+re.escape(oldn)+r'\b',lambda _:newn,t)
    for term in ('(K.isCompact.union L.isCompact).totallyBounded','hc.totallyBounded'):
        t=t.replace('totallyBounded_convexHull _ '+term,'totallyBounded_convexHull.mpr '+term)
    lines=t.splitlines(keepends=True)
    for i,j,changed in reversed(extra.get(rel,[])):lines[i:j]=changed
    b=''.join(lines).encode();checked(sha(b)==new,'wrong reconstructed source '+rel);return b
arch={}
for arc in [O/'SOURCE-DRAFT.md',O/'PHYSICAL-SOURCE-DRAFT.md',O/'GLOBAL-SOURCE-DRAFT.md',I/'S0004-IID-SOURCE-DRAFT.md']:
    ents=re.findall(r'^#{2,3} \x60([^\x60]+\.lean)\x60\n(?:\n\x60SHA-256 ([0-9a-f]{64})\x60\n)?\n\x60\x60\x60lean\n(.*?)\n\x60\x60\x60$',arc.read_text(),re.M|re.S)
    checked(ents,'empty archive '+arc.name)
    for raw,claimed,t in ents:
        rel=str(clean(raw));b=(t+'\n').encode()
        checked((not claimed or sha(b)==claimed) and (rel not in arch or arch[rel]==b),'archive mismatch '+rel);arch[rel]=b
rows=re.findall(r'^\|\s*\d+\s*\|\s*(project|XTT|iid|bridge)\s*\|\s*\x60([^\x60]+)\x60\s*\|\s*\x60([0-9a-f]{16})\x60', (O/'REPLAY-PLAN.md').read_text(),re.M)
checked(rows,'no manifest rows');mod={};roots={'project':Path('.'),'iid':I.relative_to(F),'bridge':O.relative_to(F)}
write_new(S/'XTT-LICENSE',run('git','show',XTT+':LICENSE',cwd=X))
checked((S/'XTT-LICENSE').read_bytes()==(O/'XTT-LICENSE.md').read_bytes(),'license/pin mismatch')
for kind,n,prefix in rows:
    checked(re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*',n) is not None and n not in mod,'bad module '+n)
    path=clean(n.replace('.','/')+'.lean')
    if kind=='XTT': b=port(str(path),run('git','show',XTT+':'+str(path),cwd=X))
    else:
        rel=str(roots[kind]/path); b=arch[rel] if rel in arch else (F/rel).read_bytes()
    checked(sha(b).startswith(prefix),'manifest/source mismatch '+n)
    write_new(sr/path,b);imports=re.findall(r'^(?:public\s+)?import\s+([^\s]+)',b.decode(),re.M)
    mod[n]={'source_sha256':sha(b),'root':kind,'path':str(path),'imports':imports}
for name,row in mod.items():
    row['internal']=[n for n in row['imports'] if n in mod]
    bad=[n for n in row['imports'] if n not in mod and not n.startswith(('Mathlib','Lean','Std','Batteries.'))]
    checked(not bad,'unstaged direct imports in '+name+': '+str(bad))
write_new(S/'source-manifest.json',(json.dumps(dict(xtt=XTT,mathlib=MATHLIB,modules=mod),indent=2)+'\n').encode())
good={}
for n,row in mod.items():
    og=out/row['path'].replace('.lean','.olean');at=attest/(n+'.json')
    if not at.is_file() or not og.is_file():continue
    rec=json.loads(at.read_text())
    if not all(d in good for d in row['internal']):continue
    if rec.get('exit')==0 and rec.get('source_sha256')==row['source_sha256'] and rec.get('object_sha256')==sha(og.read_bytes()) and rec.get('dependency_objects')=={d:good[d] for d in row['internal']}:
        good[n]=rec['object_sha256']
print(f'{len(mod)} pinned modules staged; {len(good)} strict source-matched receipts.')
if a.status:print('ready: '+', '.join(n for n,v in mod.items() if n not in good and all(d in good for d in v['internal'])))
if not a.check and not a.audit:sys.exit(0)
checked(a.lock is not None,'--lock is required for compiler use')
target='S0004ProbPlanarStatement' if a.audit else a.check;checked(target in mod,'not a manifest module');r=mod[target]
if not a.audit and target in good:print('already strict:',target);sys.exit(0)
need=[target] if a.audit else r['internal'];checked(all(n in good for n in need),'missing strict dependencies: '+', '.join(n for n in need if n not in good))
ver=run('lean','--version').decode().strip()
checked('version 4.35.0,' in ver,'wrong Lean executable: '+ver)
env=dict(os.environ);env['LEAN_PATH']=str(out)+':'+env.get('LEAN_PATH','');stamp=utc().replace(':','-');label='FinalAudit' if a.audit else target;log=logs/(label+'.'+stamp+'.log')
if a.audit:
    file=sr/'S0004EndAudit.lean';write_new(file,b'import S0004ProbPlanarStatement\n#print axioms KiwiLean.S0004.Global.planar_ellipse_convex_position\n');args=['lean',*STRICT_FLAGS,file.name]
else:
    ob=out/r['path'].replace('.lean','.olean');checked(ob.resolve().is_relative_to(out),'unsafe output path');ob.parent.mkdir(parents=True,exist_ok=True);args=['lean',*STRICT_FLAGS,'-o',str(ob),r['path']]
with open(a.lock,'a') as lock:
    fcntl.flock(lock,fcntl.LOCK_EX);start=utc()
    with log.open('w') as f:run0=subprocess.run(args,cwd=sr,env=env,stdout=f,stderr=subprocess.STDOUT)
rc=run0.returncode;rec=dict(name=label,source_sha256=sha(file.read_bytes()) if a.audit else r['source_sha256'],lean=ver,xtt=XTT,mathlib=MATHLIB,argv=args,started_utc=start,ended_utc=utc(),exit=rc,log_sha256=sha(log.read_bytes()),dependency_objects={n:good[n] for n in need})
if not rc and a.audit:
    q=re.fullmatch(r"'KiwiLean\.S0004\.Global\.planar_ellipse_convex_position' depends on axioms: \[(.*?)\]", log.read_text().strip())
    checked(q and {w.strip() for w in q[1].split(',')}=={'propext','Classical.choice','Quot.sound'},'unexpected axiom print; not certified')
if not rc and not a.audit:rec['object_sha256']=sha(ob.read_bytes())
record=json.dumps(rec,indent=2)+'\n';log.with_suffix('.json').write_text(record)
if not rc:(attest/(label+'.json')).write_text(record)
print(log.read_text(),end='');print('exit',rc,label);sys.exit(rc)
