#!/usr/bin/env python3
"""Reconstruct only the audited Apache-2.0 OpenAI Saxl slice, never the entire math repository.
Usage: python3 reconstruct-saxl.py --output /tmp/saxl-src [--upstream /path/to/openai-math]
The optional local clone is read-only and allows a fully offline replay at the recorded pin.
"""
import argparse, concurrent.futures, hashlib, json, os, urllib.request
from pathlib import Path
HERE=Path(__file__).resolve().parent
M=json.loads((HERE/'SAXL-PORT.json').read_text())
C=json.loads((HERE/'CONTRACTION-PORT.json').read_text())
assert C['commit']==M['commit'] and C['license']==M['license']
ALLOWED=tuple(x['path'] for x in M['files']+C['files'])

def sha(x): return hashlib.sha256(x).hexdigest()
def git_blob(x): return hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,required=True);p.add_argument('--upstream',type=Path);args=p.parse_args();dest=args.output.resolve();dest.mkdir(parents=True,exist_ok=True)
 def build(row):
  rel=row['path']; path=Path(rel)
  if path.is_absolute() or '..' in path.parts or path.suffix!='.lean' or rel not in ALLOWED or path.parts[:2]!=('OAI','RepresentationTheory'): raise ValueError(f'not a Saxl source: {rel}')
  source=(args.upstream/'lean'/rel).read_bytes() if args.upstream else urllib.request.urlopen(f"https://raw.githubusercontent.com/openai/math/{M['commit']}/lean/{rel}",timeout=60).read()
  if git_blob(source)!=row['git_blob'] or sha(source)!=row['upstream_sha256']: raise ValueError(f'upstream source mismatch: {rel}')
  raw=source.decode().splitlines(keepends=True);last=len(raw)
  if 'pieces' in row:
   out=[];cursor=0
   for piece in row['pieces']:
    if piece[0]=='copy':
     lo,hi=piece[1:];assert 0<=cursor<=lo<=hi<=len(raw)
     out.extend(raw[lo:hi]);cursor=hi
    elif piece[0]=='literal':out.extend(piece[1])
    else:raise ValueError(f'unknown source operation: {rel}')
   raw=out
  else:
   for lo,hi,before,after in reversed(row['edits']):
    if hi>last or raw[lo:hi]!=before:raise ValueError(f'port hunk mismatch: {rel}')
    raw[lo:hi]=after;last=lo
  result=''.join(raw).encode()
  if sha(result)!=row['ported_sha256']:raise ValueError(f'ported source mismatch: {rel}')
  out=dest/path
  if out.exists() and out.read_bytes()!=result:raise ValueError(f'refusing to overwrite a different source: {out}')
  out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(result)
  return rel
 with concurrent.futures.ThreadPoolExecutor(5) as pool: files=list(pool.map(build,M['files']+C['files']))
 print(f"Verified and materialized {len(files)} pinned OpenAI Lean modules from {M['commit']}")
if __name__=='__main__':main()
