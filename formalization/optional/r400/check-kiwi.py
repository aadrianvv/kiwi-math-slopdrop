"""Fresh named verification from a Kiwi checkout with the donor prefix already built."""
from pathlib import Path
import hashlib, json, os, subprocess, sys
packet=Path(__file__).resolve().parent
repo=Path(sys.argv[1]).resolve()
source=repo/'formalization'
stage=Path(os.environ['TAU_STAGE']).resolve()
out=stage/'kiwi'
out.mkdir(exist_ok=False)
os.environ['LEAN_PATH']=str(out)+':'+str(stage)+':'+os.environ['LEAN_PATH']
os.environ['LEAN_NUM_THREADS']='1'
manifest=json.loads((packet/'manifest.json').read_text())
hashes={v['path']:v['dotSha256'] for v in manifest['publicDelta']}
opts=['lean','-j1','-M5600','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-DwarningAsError=true','--error=hasSorry']
for rec in manifest['buildOrder']:
    path=repo/rec['path']
    digest=hashlib.sha256(path.read_bytes()).hexdigest()
    if digest not in (rec['sha256'],hashes.get(rec['path'])):raise SystemExit('Unexpected source: '+str(path))
    root=source/'optional/r400' if rec['path'].startswith('formalization/optional/r400/') else source
    target=out/path.relative_to(root).with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run([*opts,'-o',str(target),str(path.relative_to(root))],cwd=root,check=True)
    print('OK',rec['module'],flush=True)
subprocess.run([*opts,str(packet/'audit-cover.lean')],cwd=source,check=True)
