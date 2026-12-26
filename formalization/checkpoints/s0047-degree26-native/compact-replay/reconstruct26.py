#!/usr/bin/env python3
"""Regenerate the degree-26 compact certificate in a fresh overlay.

Usage: python3 reconstruct26.py /path/to/kiwi/formalization /path/to/new/overlay
You may audit byte-for-byte against a separate existing overlay with --against.
Writes only new files or confirms byte-identical ones. Uses no packages or network.
This verifies source reproducibility, not acceptance by Lean's kernel.
"""
import argparse, collections, hashlib, json, os, re, shutil, sys, tempfile
from pathlib import Path
assert __debug__, 'run without -O'
sys.dont_write_bytecode=True
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('formalization',type=Path);ap.add_argument('output',type=Path)
ap.add_argument('--against',type=Path);args=ap.parse_args()
here=Path(__file__).resolve().parent
formal=args.formalization.resolve(); output=args.output.resolve();pref=Path('KiwiLean/S0047')
if not (formal/pref/'FiniteAtlas26Data.lean').is_file():ap.error('expected Kiwi formalization root')
if output==formal:ap.error('select a distinct output directory')
def sha(b):return hashlib.sha256(b).hexdigest()
def write_if_new(p,b):
 if p.exists():
  if p.read_bytes()!=b:raise RuntimeError('refusing to alter '+str(p))
 else:p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
with tempfile.TemporaryDirectory(prefix='kiwi-n26-repro-') as td:
 tmp=Path(td);generated=tmp/pref;generated.mkdir(parents=True)
 os.environ['KIWI_FORMALIZATION']=str(formal);os.environ['KIWI_CERT_OVERLAY']=str(tmp)
 for name in ['FiniteMemoReplay','FiniteEndpointOracle','Finite26PrefixMoments']:
  f=name+'.lean';sources=[here/f,here/'templates'/(f+'.in'),formal/pref/f]
  src=next((x for x in sources if x.is_file()),None)
  if src is None:raise FileNotFoundError(f)
  shutil.copyfile(src,generated/f)
 import gen26,gen26finish,gen26weights,gen26portable,gen26targets,gen26fair,gen26compact,gen26pack,gen26entries,gen26slices,gen26fairweights
 gen26.make();gen26finish.writebounds();gen26weights.makeW()
 gen26portable.makeportable();gen26targets.run();gen26fair.fair();gen26pack.pack();gen26compact.make();gen26entries.materialize();gen26slices.go();gen26fairweights.fairweights()
 def go(name):
  if name in seen:return
  seen.add(name)
  p=generated/(name+'.lean')
  if not p.is_file():return
  t=p.read_text()
  for m in re.findall(r'^import KiwiLean\.S0047\.(\w+)$',t,re.M):go(m)
  reach.append(p)
 seen=set();reach=[]
 go('Finite26CompactOptimal')
 manifest={}
 for f in reach:
  k=str(pref/f.name); b=f.read_bytes(); manifest[k]=sha(b)
  if args.against and (args.against/k).read_bytes()!=b:raise RuntimeError('different generated source: '+k)
 for f in reach:write_if_new(output/pref/f.name,f.read_bytes())
 write_if_new(output/'MANIFEST.json',(json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode())
 print('Reproducible overlay:',len(manifest),'exact Lean source files.')
