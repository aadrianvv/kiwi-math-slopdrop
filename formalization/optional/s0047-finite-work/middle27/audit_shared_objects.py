#!/usr/bin/env python3
"""Read-only census of a single-root compile with source/recursive-import receipts.
Print native object and source hashes; return failure if any local dependency is
missing or stale. This is an integrity audit, not a substitute for Lean replay.
Repeat `--src` in the exact source-search order used to build the objects.
"""
import argparse, hashlib, json, pathlib, re

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--src',action='append',type=pathlib.Path,required=True)
p.add_argument('--objects',type=pathlib.Path,required=True)
p.add_argument('module',nargs='+')
a=p.parse_args(); seen={}; keys={}; failures={}

def sha(bs):return hashlib.sha256(bs).hexdigest()
def find(m):
    rel=pathlib.Path(*m.split('.')).with_suffix('.lean')
    return next((d/rel for d in a.src if (d/rel).is_file()),None)
def scan(s):
    s=re.sub(r'/\-.*?\-/', '',s,flags=re.S); ret=[]
    for ln in s.splitlines():
        x=re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$',ln)
        if x:ret.extend(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*(?:\.[A-Za-z0-9_']+)*",x[1].split('--')[0]))
    return ret

def audit(m):
    if m in keys:return keys[m]
    path=find(m)
    if path is None:
        keys[m]='external';return 'external'
    data=path.read_bytes(); dep={d:audit(d) for d in scan(data.decode())}
    source=sha(data); sig={'source':source,'imports':dep}
    token='canonical:'+sha(json.dumps(sig,sort_keys=True).encode());keys[m]=token
    obj=(a.objects/pathlib.Path(*m.split('.'))).with_suffix('.olean');rec=obj.with_suffix('.receipt.json')
    state='missing'; object_hash=None
    if obj.is_file() and rec.is_file():
        try: matched=(json.loads(rec.read_text())==sig)
        except (OSError,ValueError):matched=False
        if matched:
            state='current';object_hash=sha(obj.read_bytes())
        else:state='stale'
    if state!='current':failures[m]=state
    seen[m]={'source_sha256':source,'object_sha256':object_hash,'dependency_key':token,'readback':state,'imports':sorted(dep)}
    return token

for m in a.module:
    if find(m) is None:raise SystemExit('Target source not found: '+m)
    audit(m)
print(json.dumps({'targets':a.module,'local_modules':len(seen),'failed':failures,'modules':seen},sort_keys=True,indent=2))
raise SystemExit(bool(failures))
