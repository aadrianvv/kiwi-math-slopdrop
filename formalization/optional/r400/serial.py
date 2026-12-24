from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib, json, os, re, subprocess, sys, tarfile, time
REV='1f9b4414105d86e487a4ac4c3d3397076a44d0d2'
ROOT='TauCeti.Analysis.Complex.Conformal.Jordan.UpperHalfPlane'
DIR=Path(os.environ["TAU_STAGE"])
pat=re.compile(r'^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\u00A0-\uFFFF]+)', re.M)
def strip(s):
    depth=0;i=0;out=[]
    while i<len(s):
        if s.startswith('/-',i):depth+=1;i+=2
        elif depth and s.startswith('-/',i):depth-=1;i+=2
        elif depth:i+=1
        elif s.startswith('--',i):
            i=s.find('\n',i)
            if i<0:break
        else:out.append(s[i]);i+=1
    return ''.join(out)
def path(module, ending=".lean"):return DIR/(module.replace(".","/")+ending)
if len(sys.argv)>1 and sys.argv[1]=="extract":
    src={}
    with tarfile.open(fileobj=sys.stdin.buffer,mode='r|gz') as tar:
        for m in tar:
            parts=m.name.split('/',1)
            if len(parts)!=2 or parts[0]!=f'TauCeti-{REV}' or not m.isfile():continue
            file=parts[1]
            if file.startswith('TauCeti/') and file.endswith('.lean'):
                b=tar.extractfile(m).read()
                src[file[:-5].replace('/','.')]=b
    deps={}
    todo=[ROOT]
    while todo:
        mod=todo.pop()
        if mod in deps:continue
        deps[mod]=sorted(set(i for i in pat.findall(strip(src[mod].decode('utf-8'))) if i.startswith('TauCeti.')))
        todo.extend(deps[mod])
    assert len(deps)==152, len(deps)
    assert hashlib.sha1(f"blob {len(src[ROOT])}\0".encode()+src[ROOT]).hexdigest()=="e62090ea06b115a80dc6ac32f594196d178b4cb4"
    for mod in sorted(deps):
        f=path(mod)
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(src[mod])
    (DIR/"source-manifest.json").write_text(json.dumps({"rev":REV,"root":ROOT,"modules":{mod:{"sha256":hashlib.sha256(src[mod]).hexdigest(),"deps":deps[mod]} for mod in sorted(deps)}},indent=2)+"\n")
    print("AUTHENTIC",len(deps),file=sys.stderr)
    sys.exit(0)
manifest=json.loads((DIR/"source-manifest.json").read_text())
mods=manifest["modules"]
assert manifest["rev"]==REV and manifest["root"]==ROOT
logdir=DIR/"logs";logdir.mkdir(exist_ok=True)
leanpath=os.environ["LEAN_PATH"].split(":")
ext=sorted(set(i for mod in mods for i in pat.findall(strip(path(mod).read_text())) if not i.startswith('TauCeti.')))
noartifact=[m for m in ext if not any((Path(p)/(m.replace(".","/")+".olean")).is_file() for p in leanpath)]
print("EXTERNAL_CACHE_MISSING",noartifact,flush=True)
if noartifact:sys.exit(2)
old={m for m in mods if path(m,".olean").exists()}
done=set(old); todo=set(mods)-done
def run(m):
    f=path(m); o=path(m,".olean")
    lean_opts = ["--root="+str(DIR),"--error=hasSorry","-DwarningAsError=true","-j1","-M3000","-o",str(o),str(f)]
    t=time.monotonic()
    with (logdir/(m+".log")).open("w") as log:
        p=subprocess.run(["timeout","180s","lean",*lean_opts],stdout=log,stderr=subprocess.STDOUT)
    return m,p.returncode,round(time.monotonic()-t,3)
print("BEGIN",len(done),len(mods),flush=True)
with ThreadPoolExecutor(max_workers=1) as pool:
    status={};err=False
    while todo or status:
        if not err:
            ready=sorted(m for m in todo if set(mods[m]["deps"])<=done)
            for m in ready[:max(0,1-len(status))]:
                todo.remove(m);status[pool.submit(run,m)]=m
        if not status:
            if err:sys.exit(1)
            raise SystemExit("Missing import or dependency cycle: "+str(sorted(todo)))
        f,_=wait(status,return_when=FIRST_COMPLETED)
        for task in f:
            m,rc,t=task.result();del status[task]
            if rc:
                err=True
                print("FAILED",m,rc,t,flush=True)
                print((logdir/(m+".log")).read_text(),flush=True)
            else:
                done.add(m);print(f"OK {len(done)}/{len(mods)} {m} {t}s",flush=True)
        if err and not status:sys.exit(1)
print("TARGET_NATIVE_GREEN",ROOT,flush=True)

