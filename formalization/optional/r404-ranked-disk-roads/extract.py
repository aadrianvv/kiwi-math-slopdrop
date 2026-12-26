#!/usr/bin/env python3
"""Make a private, source-faithful rank-7 ring-data import cut (no writes to checkout).

Usage: python3 extract.py path/to/formalization NEW-EMPTY-DIRECTORY
The three owner modules are patched only in the output directory so each
canonical declaration still has exactly one owner in that materialized tree.
The ordinary checkout and its cached objects must stay untouched.
"""
import hashlib
from pathlib import Path
import sys

FILES = {
    'DiskOrder': '11afab9184f5789c54127c310f69589b6aa10a304517891efad371697da9f877',
    'DiskRadial': 'a7b365190ae737295970cfd75325037dacff4a15e7b708d553cc918868b3cbfc',
    'DiskCompare': '8360d838a36024d0f16a24a7089d20b1f8728829fdd545f0887e120c5b5af927',
}
BLOCKS = [
    ('DiskOrder','def joined ', 'bf5b82298feed64bb86fe36834fb522edd73cc2485b42491a1d898c1be346fed'),
    ('DiskOrder','def inside ', '780d74ac51af706b936063a0c49520fff42940ed6b46e0dffa8918873e4da6ca'),
    ('DiskRadial','structure Routes ', '437318ebc70a2bf69d4b896da812d841bbecd372896057a709378786ccfd6895'),
    ('DiskRadial','def radial ', '6aaacdd647b189611c5a1676c8a748fff52edf35bb2691f3e0851ff630441a6a'),
    ('DiskCompare','def rings ', 'b0bf0762c11246fdd5a9b8ce27056d8ae9443c8e062ea4970d1409d465a3b88b'),
]
CORE = 'Dec26OptionalOriginalRankedRingData'
ROOT = 'KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim'
def digest(b): return hashlib.sha256(b).hexdigest()

def extract(src,out):
    src, out = Path(src).resolve(), Path(out).resolve()
    if src == out or src in out.parents or out in src.parents:
        raise ValueError('use a separate private output outside the checkout')
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise ValueError('output must be new or empty')
    parent = Path('KiwiLean/R404')
    raw={n:(src/parent/(n+'.lean')).read_bytes() for n in FILES}
    for n,b in raw.items():
        if digest(b)!=FILES[n]: raise ValueError('owner changed: '+n)
    core_blocks=[]; patched=dict(raw)
    for n,marker,expected in BLOCKS:
        b=raw[n]; tag=b'\n'+marker.encode()
        if b.count(tag)!=1: raise ValueError('ambiguous declaration: '+marker)
        a=b.index(tag)+1; z=b.index(b'\n\n',a)+1; block=b[a:z]
        if digest(block)!=expected: raise ValueError('declaration changed: '+marker)
        core_blocks.append(block)
        patched[n]=patched[n].replace(block,b'',1)
    target=out/parent
    target.mkdir(parents=True,exist_ok=False)
    pre=b'import KiwiLean.R404.TriangularClockThreads\nimport KiwiLean.R404.TriangularArmTranslation\n'
    pre+=('\nnoncomputable section\nnamespace '+ROOT+'\nopen Set Clock\nopen scoped Classical\n\n').encode()
    full=pre+b'\n'.join(core_blocks)+('\nend '+ROOT+'\nend\n').encode()
    for n,marker,expected in BLOCKS:
        if full.count(('\n'+marker).encode())!=1: raise ValueError('generated declaration ownership error')
    (target/(CORE+'.lean')).write_bytes(full)
    imp=('import KiwiLean.R404.'+CORE+'\n').encode()
    for n,b in patched.items(): (target/(n+'.lean')).write_bytes(imp+b)
    endpoint=Path(__file__).with_name('Dec26VerifiedOriginalRankedRings.lean.in')
    (target/'Dec26VerifiedOriginalRankedRings.lean').write_bytes(endpoint.read_bytes())
    print('5/5 byte-identical declarations from 3/3 pinned owners; generated core SHA256',digest(full))
if __name__=='__main__':
    if len(sys.argv)!=3: raise SystemExit(__doc__)
    extract(*sys.argv[1:])

