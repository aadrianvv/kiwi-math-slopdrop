#!/usr/bin/env python3
"""Source-only, deterministic reconstruction of the nested finite degree-26 proof.
Prerequisites: the immutable base formalization and the reconstructed S0047
OAI/TauCeti sources. Writes only the explicitly supplied EMPTY workspace."""
import argparse,hashlib,json,os,subprocess,sys
from pathlib import Path
assert __debug__,'do not use -O'
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--formalization',type=Path,required=True);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--saxl',type=Path,required=True);p.add_argument('--tau',type=Path,required=True);p.add_argument('--base-generators',type=Path,help='defaults to the parent compact-replay directory');p.add_argument('--transport',type=Path,help='standalone strictly checked FiniteRecursiveEndpointOracle.lean from this checkpoint');a=p.parse_args()
here=Path(__file__).resolve().parent;g=(a.base_generators or here.parent).resolve();f=a.formalization.resolve();w=a.workspace.resolve();o=w/'generated';sx=a.saxl.resolve();tx=a.tau.resolve();t=(a.transport or g.parents[2]/'KiwiLean/S0047/FiniteRecursiveEndpointOracle.lean').resolve()
assert all(x.exists() for x in [g/'reconstruct26.py',sx/'OAI',tx/'TauCeti',f/'KiwiLean/S0047',t]),'missing prerequisite source'
if w.exists() and any(w.iterdir()):raise ValueError('workspace must be absent or empty; existing source is never overwritten')
w.mkdir(parents=True,exist_ok=True)
def run(*a,env=None):subprocess.run([sys.executable,'-B',*map(str,a)],check=True,env=env)
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()
run(g/'reconstruct26.py',f,o)
v=w/'v1.json'
run(g/'reconstruct-suffix26.py',v,env={**os.environ,'KIWI_FORMALIZATION':str(f),'KIWI_CERT_OVERLAY':str(o)})
assert json.loads(v.read_bytes())==json.loads((g/'complement-manifest.json').read_bytes()),'unexpected starting suffix'
run(g/'thin-prefix-import26.py',f,o,'--saxl',sx,'--tau',tx,'--apply')
m=w/'separated.json';run(here/'source-first26.py',o,v,'--manifest',m);run(here/'physical-prefix26.py',f,o,m)
b=t.read_bytes();assert git(b)=='5a72003eb343192acd3732c37d4f8f5813296588';(o/'KiwiLean/S0047/FiniteRecursiveEndpointOracle.lean').write_bytes(b)
for kind in ['source','target']:
 out=w/(kind+'.json');run(here/('recursive-'+kind+'26.py'),f,o,here/'generation-inputs.json','--emit','--manifest',out)
 assert out.read_bytes()==(here/('recursive-'+kind+'26-manifest.json')).read_bytes(),'regeneration mismatch '+kind
# Post-generation proof repairs from the native compiler: change neither definitions nor data.
post_native_repairs={'Finite26DirectAgrees.lean':'4c6d211090866de1344c83cb024f34891544d66cf549a634851a02a8b72965ef','Finite26SuffixCorrect.lean':'6cbd4fe9e27a7e0051ac7d108bacd70927889efe'}
for nm,prev in post_native_repairs.items():
 rel='KiwiLean/S0047/'+nm; dst=o/rel;meta=json.loads((here/'source-scope.json').read_bytes())['files'][rel]
 ck=(lambda v:hashlib.sha256(v).hexdigest()) if meta['type']=='original_overlay' else git
 assert ck(dst.read_bytes())==prev,'unexpected historical proof before repair: '+nm
 verified=(here/nm).read_bytes();assert ck(verified)==meta['checksum'],'unexpected repair source: '+nm
 dst.write_bytes(verified)
run(here/'check_nested26.py','--formalization',f,'--overlay',o,'--saxl',sx,'--tau',tx,'--plan-only')
print('Source reconstruction complete; this does not assert native acceptance of the full signed degree.')
