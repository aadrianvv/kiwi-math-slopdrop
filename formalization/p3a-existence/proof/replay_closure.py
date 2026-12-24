import os,re,sys,time,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
root=Path(__file__).resolve().parent
os.chdir(root)
log=root/'recovery-logs';log.mkdir(exist_ok=True)
mods={}
external={}
def pmod(m): return root/(m.replace('.','/')+'.lean')
def add(m):
 if m in mods:return
 p=pmod(m)
 if not p.is_file():raise RuntimeError(m)
 d=set(re.findall(r'^(?:public |private )?import (?:all )?([\w.]+)',p.read_text(),re.M))
 mods[m]={s for s in d if pmod(s).is_file() and not s.startswith('KiwiLean.')}
 external[m]={s for s in d if s.startswith(('KiwiLean.','DiophantineApproximation.','ArithmeticHeights.'))}
 for s in mods[m]:add(s)
for m in sys.argv[1:]:add(m)
def ext_ready(m):
 path=m.replace('.','/')+'.olean'
 return (root/path).is_file() or (root.parent/'p3a-subspace-replay/compiled'/path).is_file()
done={m for m in mods if pmod(m).with_suffix('.olean').is_file() and pmod(m).with_suffix('.olean').stat().st_mtime >= pmod(m).stat().st_mtime}
while True:
 stale={m for m in done if any(d not in done or
    pmod(d).with_suffix('.olean').stat().st_mtime > pmod(m).with_suffix('.olean').stat().st_mtime
    for d in mods[m])}
 if not stale:break
 done-=stale
seen=set(done)
def run(m):
 p=pmod(m)
 with (log/(m+'.log')).open('wb') as f:
  return subprocess.run(['bash','replay_upstream.sh','-o',str(p.with_suffix('.olean')),str(p)],cwd=root,stdout=f,stderr=subprocess.STDOUT).returncode
with ThreadPoolExecutor(max_workers=4) as pool:
 running={}
 idle=0
 while len(done)<len(mods):
  for m in mods:
   if len(running)>=4:break
   if m in seen or not mods[m]<=done or not all(ext_ready(x) for x in external[m]):continue
   seen.add(m);running[pool.submit(run,m)]=m
  if not running:
   if any(m not in seen and mods[m]<=done for m in mods) and idle<300:
    idle+=1;time.sleep(2);continue
   break
  idle=0
  fs,_=wait(running,return_when=FIRST_COMPLETED)
  for f in fs:
   m=running.pop(f)
   if f.result():
    print('FAIL',m,(log/(m+'.log')).read_text()[-2500:],flush=True)
   else:
    done.add(m);print(len(done),m,flush=True)
 print(f'Checked {len(done)} of {len(mods)} modules.',flush=True)

if len(done)!=len(mods):
 sys.exit(1)
