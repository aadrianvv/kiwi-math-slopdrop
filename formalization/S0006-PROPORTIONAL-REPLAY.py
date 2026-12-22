from pathlib import Path
import os,subprocess,sys
root=Path(__file__).resolve().parent
cache=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/'.lake/cold-s0006'
seen=set(); order=[]
def visit(name):
    if name in seen:return
    seen.add(name)
    p=root/(name.replace('.','/')+'.lean')
    if not p.exists():return
    for line in p.read_text().splitlines():
        if line.startswith('import '):
            for m in line[7:].split():visit(m)
    order.append((name,p))
visit('KiwiLean.S0006.SaturatedComplete')
env=os.environ.copy()
env['LEAN_PATH']=str(cache)+':'+':'.join(p for p in env.get('LEAN_PATH','').split(':') if p and not (Path(p)/'KiwiLean').exists())
for name,p in order:
    out=cache/(name.replace('.','/')+'.olean')
    if out.exists():
        print('REUSE previously cold-checked',p.relative_to(root),flush=True)
        continue
    out.parent.mkdir(parents=True,exist_ok=True)
    print('CHECK',p.relative_to(root),flush=True)
    subprocess.run(['lean','-j1','-DwarningAsError=true','--error=hasSorry','-o',str(out),str(p.relative_to(root))],cwd=root,env=env,check=True)
print('COMPLETE',len(order),'modules including reused independently cold-checked dependencies',flush=True)
