import os,re,sys,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
root=Path(__file__).resolve().parent
base=root.parent/'lean-smoke-v4.35.0'
build=root/'compiled';build.mkdir(exist_ok=True)
logs=root/'logs';logs.mkdir(exist_ok=True)
env=os.environ.copy()
env['LEAN_PATH']=':'.join(str(p) for p in [build,root,base/'mathlib/.lake/build/lib/lean', *[p/'.lake/build/lib/lean' for p in (base/'mathlib/.lake/packages').iterdir()]])
lean=str(base/'lean-4.35.0-linux/bin/lean')
def path(m,ext='.lean'): return Path(m.replace('.','/')+ext)
deps={}
def add(m):
 if m in deps:return
 p=root/path(m)
 im=[s for s in re.findall(r'^(?:public |private )?import (?:all )?([\w.]+)',p.read_text(),re.M) if (root/path(s)).is_file()]
 deps[m]=set(im)
 for s in im:add(s)
add(sys.argv[1] if len(sys.argv)>1 else 'DiophantineApproximation.UnitEquationSeveral')
print(f'closure = {len(deps)}',flush=True)
done={m for m in deps if (build/path(m,'.olean')).exists()}
seen=set(done)
def run(m):
 dest=build/path(m,'.olean'); dest.parent.mkdir(parents=True,exist_ok=True)
 with open(logs/(m+'.log'),'w') as f:
  return subprocess.run([lean,'-j1','-DwarningAsError=false','-R',str(root),'-o',str(dest),str(root/path(m))],cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
with ThreadPoolExecutor(max_workers=4) as pool:
 running={}
 while len(done)<len(deps):
  for m,d in deps.items():
   if len(running)>=4:break
   if m in seen or not d<=done:continue
   seen.add(m);running[pool.submit(run,m)]=m
  if not running:break
  fs,_=wait(running,return_when=FIRST_COMPLETED)
  for f in fs:
   m=running.pop(f)
   if f.result():
    print('FAIL',m, (logs/(m+'.log')).read_text()[-2400:],flush=True)
   else:
    done.add(m);print(len(done),m,flush=True)
 print('completed',len(done),'of',len(deps),flush=True)
