#!/usr/bin/env python3
"""Strictly replay the listed Kiwi S0047 source closure (no native_decide or trusted generated table).
Run through `lake env` in formalization, after OAI, the S0047 structural modules, and TauCeti
have been built. --deps points at ROOT(S) of those separate object trees. Positional terminal
names select a smaller closure. An empty fresh --out is safest. --check-only needs no objects.
"""
from pathlib import Path
import argparse,hashlib,os,json,re,subprocess
w=Path(__file__).resolve().parent;src=w.parent.parent;man=json.loads((w/'strict-kernel-checkpoint.json').read_text());units=man['units'];fmt='KiwiLean.S0047.'
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--out',type=Path);p.add_argument('--deps',type=Path,action='append',default=[]);p.add_argument('--check-only',action='store_true');p.add_argument('terminal',nargs='*');a=p.parse_args();sel=a.terminal or sorted(units);todo=[];seen=set();external=set();rs=re.compile(r'(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^/\n-]+)')
def visit(name):
 if name in seen:return
 if name not in units:raise ValueError('Not present in the strict manifest: '+name)
 seen.add(name);rel=(fmt+name).replace('.','/')+'.lean';source=(src/rel).read_bytes()
 if hashlib.sha256(source).hexdigest()!=units[name]['source']:raise ValueError('Source hash mismatch: '+rel)
 for line in rs.findall(source.decode()):
  for dep in line.split():
   if dep.startswith(fmt) and dep[len(fmt):] in units:visit(dep[len(fmt):])
   elif dep.startswith(('OAI.','KiwiLean.','TauCeti.')):external.add(dep)
 todo.append((name,rel))
for root in sel:visit(root.removeprefix(fmt))
print(f'Validated {len(todo)} exact Kiwi source hashes; {len(external)} additional direct upstream imports.')
if a.check_only:quit()
if not a.out:raise SystemExit('Pass --out NEW_DIR to compile, or --check-only for a source audit.')
out=a.out.resolve();out.mkdir(parents=True,exist_ok=True);version=subprocess.check_output(['lean','--version'],text=True)
if not re.search(r'\bversion 4\.35\.0(?:,|\s)',version):raise RuntimeError('Expected Lean 4.35.0, got '+version)
for tree in a.deps:
 base=tree.resolve()
 if not base.is_dir() or base==out:raise ValueError(f'Invalid external root {base}')
 for pkg in ['KiwiLean','OAI','TauCeti']:
  for q in (base/pkg).rglob('*.olean*'):
   rel=q.relative_to(base);key=str(rel).split('.olean')[0].replace('/','.')
   if key.startswith(fmt) and key[len(fmt):] in units:continue
   dst=out/rel
   if not dst.exists():dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(q.resolve())
for dep in sorted(external):
 rel=dep.replace('.','/')+'.olean'
 if not (out/rel).exists() and not any((Path(b)/rel).exists() for b in os.environ.get('LEAN_PATH','').split(':') if b):
  raise SystemExit('Missing external object '+dep+'; compile the pinned external sources and supply --deps.')
env=os.environ.copy();env['LEAN_PATH']=str(out)+':'+env.get('LEAN_PATH','');flags=['lean','-j1','-DwarningAsError=true','--error=hasSorry']
for name,rel in todo:
 o=(out/rel).with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
 if o.is_symlink():raise RuntimeError('Refusing to overwrite an outside object: '+str(o))
 r=subprocess.run(flags+['-o',str(o),rel],cwd=src,env=env,capture_output=True,text=True);print(r.stdout,end='');print(r.stderr,end='');r.check_returncode()
 for line in units[name]['kernelOutput']:
  if line not in r.stdout+r.stderr:raise RuntimeError('Expected axiom audit was not reproduced: '+line)
print(f'Passed {len(todo)} strict source compilations.')
