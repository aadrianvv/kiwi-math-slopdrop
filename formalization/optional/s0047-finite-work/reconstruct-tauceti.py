#!/usr/bin/env python3
"""Materialize only the selected, pinned Apache sources, optionally from an offline checkout.
Usage: python reconstruct-tauceti.py TARGET [--upstream /path/to/TauCeti]
Every downloaded and patched file is verified against the supplied SHA-256 manifest.
"""
import argparse,hashlib,json,shutil,subprocess,urllib.request
from pathlib import Path
here=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("target",type=Path);ap.add_argument("--upstream",type=Path)
ap.add_argument("--include-lr",action="store_true",help="also materialize the twelve pinned Young-tableau and Schur dependencies used by split-square LR induction")
opts=ap.parse_args(); dst=opts.target.resolve();dst.mkdir(parents=True,exist_ok=True)
manifest=json.loads((here/"TAUCETI-PORT.json").read_text());pin=manifest["pin"]
if opts.include_lr:
 extra=json.loads((here/"TAUCETI-LR-PORT.json").read_text())
 assert extra['pin']==pin and extra['license']==manifest['license']
 for rel,data in extra['files'].items():
  if rel in manifest['files'] and manifest['files'][rel]!=data:raise RuntimeError('conflicting source hashes: '+rel)
  manifest['files'][rel]=data
def sha(x):return hashlib.sha256(x).hexdigest()
for rel,meta in manifest["files"].items():
 out=dst/rel
 if out.exists() and sha(out.read_bytes())==meta["ported"]:continue
 raw=(opts.upstream/rel).read_bytes() if opts.upstream else urllib.request.urlopen(f"https://raw.githubusercontent.com/TauCetiProject/TauCeti/{pin}/{rel}",timeout=60).read()
 if sha(raw)!=meta["upstream"]:raise RuntimeError("upstream hash mismatch: "+rel)
 out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(raw)
 if "patch" in meta:
  patch=(here/meta["patch"]).read_bytes()
  subprocess.run(["patch","-s","--forward","--batch","--fuzz=0","-p1","-i","-"],input=patch,cwd=dst,check=True)
 if sha(out.read_bytes())!=meta["ported"]:raise RuntimeError("ported hash mismatch: "+rel)
print(f"Verified {len(manifest['files'])} TauCeti files at {pin}")
