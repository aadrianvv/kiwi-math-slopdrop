#!/usr/bin/env python3
"""Replay character dependencies from a reconstructed source tree.
Usage: lake env python3 replay-character.py SRC OUT [MODULE ...]
Run from formalization/ at the specified Lean/Mathlib pin. No compiled external objects supplied.
"""
import argparse,hashlib,json,os,re,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent;d=json.loads((here/"TAUCETI-PORT.json").read_text())
ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("src",type=Path);ap.add_argument("out",type=Path)
ap.add_argument("module",nargs="*",default=[]);a=ap.parse_args()
src=a.src.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True);done=set()
v=subprocess.run(["lean","--version"],capture_output=True,check=True,text=True).stdout
assert "version 4.35.0," in v,v
ev=dict(os.environ); ev["LEAN_PATH"]=str(out)+":"+ev.get("LEAN_PATH","")
def build(k):
 if k in done:return
 rel=k.replace(".","/")+".lean";p=src/rel;data=p.read_bytes()
 if hashlib.sha256(data).hexdigest()!=d["files"][rel]["ported"]:raise RuntimeError("hash mismatch: "+rel)
 for line in re.findall(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^/\n-]+)",data.decode()):
  for n in line.split():
   if n.startswith("TauCeti."):build(n)
 o=out/rel.replace(".lean",".olean");o.parent.mkdir(parents=True,exist_ok=True)
 subprocess.run(["lean","-j1","-DwarningAsError=true","--error=hasSorry","-o",str(o),rel],check=True,cwd=src,env=ev)
 done.add(k)
for k in a.module or d["roots"]:build(k)
print(f"{len(done)} source modules replayed")
