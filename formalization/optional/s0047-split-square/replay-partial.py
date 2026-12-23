#!/usr/bin/env python3
"""Strictly rebuild the published S0047 checkpoint in a fresh directory, with package Mathlib
objects as the only reusable Lean dependencies. Invoke through `lake env python3`."""
import argparse,hashlib,json,os,shutil,subprocess,sys
from pathlib import Path
Q=Path(__file__).resolve().parent;F=Q.parent.parent
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workdir',type=Path,required=True);p.add_argument('--upstream',type=Path);p.add_argument('--status',action='store_true',help='validate the sources; do not invoke Lean');args=p.parse_args();M=json.loads((Q/'S0047-PARTIAL-CLOSURE.json').read_text());W=args.workdir.resolve();W.mkdir(parents=True,exist_ok=True);S=W/'src';S.mkdir(exist_ok=True);O=W/'out';O.mkdir(exist_ok=True);hashbytes=lambda x:hashlib.sha256(x).hexdigest();cmd=[sys.executable,str(Q/'reconstruct-saxl.py'),'--output',str(S)]
if args.upstream:cmd+=['--upstream',str(args.upstream.resolve())]
subprocess.run(cmd,check=True);done={}
for r in M['modules']:
 k=r['module']; rel=k.replace('.','/');s=S/(rel+'.lean');s.parent.mkdir(parents=True,exist_ok=True)
 if k.startswith('KiwiLean.'):
  x=(F/(rel+'.lean')).read_bytes()
  if s.exists() and s.read_bytes()!=x:raise SystemExit(f'work directory holds a different source: {k}')
  s.write_bytes(x)
 if hashbytes(s.read_bytes())!=r['source_sha256']:raise SystemExit(f'source digest failed: {k}')
 actual=[m for line in s.read_text().splitlines() if line.startswith('import ') for m in line[7:].split() if m.startswith(('OAI.','KiwiLean.'))]
 if actual!=r['direct'] or any(m not in done for m in actual):raise SystemExit(f'source graph mismatch: {k}')
 done[k]=True
print('Verified',len(done),'source hashes and dependencies',flush=True)
if not args.status:
 if list(O.rglob('*.olean')):raise SystemExit('strict replay requires a fresh object directory')
 version=subprocess.check_output(['lean','--version'],text=True);assert 'version 4.35.0' in version,version
 packages=F/'.lake/packages';cache=[d/'.lake/build/lib/lean' for d in packages.iterdir() if d.is_dir()];cache=[str(d.resolve()) for d in cache if d.is_dir()];
 if not any((Path(d)/'Mathlib.olean').is_file() for d in cache):raise SystemExit('install/cache the pinned mathlib first')
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(O),*cache]));traces=[]
 for r in M['modules']:
  k=r['module'];rel=k.replace('.','/');out=O/(rel+'.olean');out.parent.mkdir(parents=True,exist_ok=True);print('Strict',k,flush=True)
  z=subprocess.run(['lean',*r['flags'],'-o',str(out),rel+'.lean'],cwd=S,env=env,capture_output=True,text=True);print(z.stdout+z.stderr,end='',flush=True)
  if z.returncode:raise SystemExit(z.returncode)
  traces.extend(x for x in z.stdout.splitlines() if 'depends on axioms:' in x)
 if traces!=M['axiom_traces']:raise SystemExit('axiom report mismatch')
 print('Strict replay passed:',len(done),'modules,',len(traces),'axiom reports')
