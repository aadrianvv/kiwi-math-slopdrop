#!/usr/bin/env python3
"""Verify the exact degree-26 source-trace proof closure saved in a receipt.
Default: check source bytes and the complete dependency graph. When --objects
is supplied, compile every non-Mathlib input into a new empty directory and
check the axiom list of each advertised theorem. This never installs software.
"""
import argparse, gzip, hashlib, json, os, re, subprocess
from collections import Counter
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('receipt', type=Path)
p.add_argument('--formalization', required=True, type=Path)
p.add_argument('--saxl', required=True, type=Path)
p.add_argument('--tau', required=True, type=Path)
p.add_argument('--overlay', type=Path, help='optional separate exact KiwiLean source overlay')
p.add_argument('--objects', type=Path, help='empty output directory for an independent native replay')
p.add_argument('--fresh-kernel', action='store_true')
a = p.parse_args()
if a.fresh_kernel and not a.objects:
    p.error('--fresh-kernel requires --objects')
f = a.formalization.resolve()
b = a.receipt.read_bytes()
J = json.loads(gzip.decompress(b) if b[:2] == b'\x1f\x8b' else b)
R, ext, reached, active, files = J['module_receipts'], set(J['external_imports']), set(), set(), []
scope = 'KiwiLean.S0047.FiniteAtlas26.'
advertised = {
    'KiwiLean.S0047.Finite26SourceTrace': [scope + 'SourceTrace.' + n for n in ('norm','energy_checked','genuine_of_rows')],
    'KiwiLean.S0047.Finite26SourceTraceSuffix': [scope + 'SourceTrace.suffix_nonzero'],
    'KiwiLean.S0047.Finite26SourceTraceComplete': [scope + 'SourceTrace.full_source_row'],
    'KiwiLean.S0047.Finite26SpectralAll': [scope + 'NativePrefixMemo.all_spectral'],
    'KiwiLean.S0047.Finite26PhysicalOrder': [scope + 'Physical.checked'],
    'KiwiLean.S0047.Finite26PhysicalTransfer': [scope + 'Physical.of_cell'],
    'KiwiLean.S0047.Finite26PhysicalFirst128': [scope + 'Physical.first_128_actual'],
    'KiwiLean.S0047.Finite26PhysicalSuffix': [scope + 'Physical.suffix_actual'],
    'KiwiLean.S0047.Finite26PhysicalEvenTurns': [scope + 'Physical.suffix_even_transpose',scope + 'Physical.suffix_with_even_turns'],
    'KiwiLean.S0047.Finite26PhysicalSpectral': [scope + 'Physical.all_spectral'],
    'KiwiLean.S0047.Finite26PhysicalOptimal': [scope + 'PhysicalDegree.degree_26_optimal'],
    'KiwiLean.S0047.Finite26RecursiveTargetOptimal': [scope + 'NativeMemoJoin.degree_26_optimal'],
}
roots = J['roots']
if not roots or any(n not in advertised for n in roots):
    raise ValueError('This checker handles only the named degree-26 source/spectral joins.')
def sha(x):
    return hashlib.sha256(x).hexdigest()
def fail(msg):
    raise ValueError(msg)
def visit(m):
    if m in reached:
        return
    if m not in R:
        if m not in ext or m.split('.')[0] in ('KiwiLean','OAI','TauCeti'):
            fail('Missing proof input: ' + m)
        reached.add(m)
        return
    if m in active or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",m):
        fail('Malformed module or import cycle: ' + m)
    active.add(m)
    ns = m.split('.')[0]
    dirs = {'KiwiLean': ([a.overlay.resolve()] if a.overlay else []) + [f],
            'OAI': [a.saxl.resolve()], 'TauCeti': [a.tau.resolve()]}[ns]
    rel = Path(m.replace('.','/') + '.lean')
    rt = next((x for x in dirs if (x/rel).is_file()),None)
    if rt is None:
        fail('Source not found: ' + m)
    x = (rt/rel).read_bytes()
    if sha(x) != R[m]['source_sha256']:
        fail('Different source bytes: ' + m)
    text = re.sub(r'/\-.*?\-/','',x.decode(),flags=re.S)
    ims=[]
    for line in re.findall(r'^[ \t]*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)',text,re.M):
        ims += re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*",line.split('--',1)[0])
    if list(dict.fromkeys(ims)) != R[m]['.imports']:
        fail('Changed imports: ' + m)
    for dep in ims:
        visit(dep)
    active.remove(m)
    reached.add(m)
    files.append((m,rt,rel))
for m in roots:
    visit(m)
if reached != set(R) | ext:
    fail('Receipt contains extra or unreachable modules.')
print('Exact input closure:',len(files),'non-Mathlib;',len(ext),'external;',
      dict(Counter(m.split('.')[0] for m,_,_ in files)),flush=True)
if not a.objects:
    raise SystemExit(0)
out = a.objects.resolve()
if out.exists() and any(out.iterdir()):
    fail('--objects must be empty; prior repository objects are not trusted.')
out.mkdir(parents=True,exist_ok=True)
def lake(*cmd):
    return subprocess.check_output(['lake','env',*cmd],cwd=f,text=True).strip()
lean = lake('sh','-c','command -v lean')
version = subprocess.check_output([lean,'--version'],cwd=f,text=True)
if not re.search(r'\b4\.35\.0\b',version):
    fail('Wrong Lean version: '+version)
env = dict(os.environ)
raw = lake('printenv','LEAN_PATH').split(os.pathsep)
dep_paths=[str(Path(f/t).resolve()) for t in raw if t and Path(f/t).resolve()!=(f/'.lake/build/lib/lean').resolve()]
env['LEAN_PATH']=os.pathsep.join([str(out),*dep_paths])
env['PATH']=str(Path(lean).parent)+os.pathsep+env.get('PATH','')
flags=['-j1','-M4200','-DwarningAsError=true','--error=hasSorry']
for m,rt,rel in files:
    obj=(out/rel).with_suffix('.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    print('CHECK',m,flush=True)
    subprocess.run([lean,*flags,'-R',str(rt),'-o',str(obj),str(rt/rel)],env=env,cwd=f,check=True)
for mod in roots:
    body='import '+mod+'\n'+''.join('#print axioms '+q+'\n' for q in advertised[mod])
    chk=subprocess.run([lean,'--stdin',*flags],input=body,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,cwd=f,check=True)
    print(chk.stdout,end='',flush=True)
    for decl in advertised[mod]:
        name="'"+re.escape(decl)+"'"
        hit=re.search(name+r' depends on axioms:\s*\[([^\]]*)\]',chk.stdout)
        if hit:
            used=set(s.strip() for s in hit[1].split(',') if s.strip())
            if not used<={'propext','Classical.choice','Quot.sound'}:
                fail('Nonstandard axiom at '+decl+': '+str(used))
        elif not re.search(name+' does not depend on any axioms',chk.stdout):
            fail('Missing axiom report for '+decl)
    if a.fresh_kernel:
        subprocess.run([lake('sh','-c','command -v leanchecker'),'--verbose','--fresh',mod],env=env,cwd=f,check=True)
