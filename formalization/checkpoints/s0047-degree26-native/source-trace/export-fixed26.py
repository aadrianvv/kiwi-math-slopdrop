#!/usr/bin/env python3
"""Read the fixed S_26 Specht character from the pinned Lean source.

No symbolic-character procedure is run. The two derived columns are traces
on the symmetric and exterior square; they are not irreducible multiplicities.
Print CSV to stdout (optionally pipe to "gzip -n"), diagnostics to stderr.
"""
import argparse, ast, csv, hashlib, math, re, sys
from collections import Counter
from itertools import accumulate
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('source', type=Path,
               help='KiwiLean/S0047/FiniteOracle26NativeWeights.lean in the checked checkout')
a = p.parse_args()
raw = a.source.read_bytes()
blob = hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
if blob != 'f465a8d6cf0404ea256c7c23ce1980e49ee9c8d3':
    raise ValueError('This is not the fixed source used by the proof.')
src = raw.decode()
indexed = ast.literal_eval(re.search(r'^def X .*?hintValue #(.+?) \(insertionDesc u\)$',src,re.M)[1])
assert all(indexed[j-1][0]<indexed[j][0] for j in range(1,len(indexed))) and len(indexed)==610
table = dict(indexed)
energies = tuple(map(int, re.search(r'^def U .*? then (\d+) else (\d+)$',src,re.M).groups()))

def partitions(n, bound):
    if n==0:
        yield ()
    else:
        for i in range(1,min(n,bound)+1):
            for tail in partitions(n-i,i):
                yield (i,*tail)

# This is exactly tenPartCode, after insertionDesc on the nontrivial cycles.
def chi(full):
    code = sum(1<<(s-1) for s in accumulate(x for x in full if x>1))
    return table.get(code,0)

N = math.factorial(26)
out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow(('partition','class_size','source_character','symmetric_square_character','exterior_square_character'))
size = norm = posE = negE = nonzero = 0
sym_trivial = ext_trivial = sym_sign = ext_sign = 0
for j,v in enumerate(partitions(26,26),start=1):
    m = Counter(v)
    c = N//math.prod(k**a*math.factorial(a) for k,a in m.items())
    t = chi(v)
    # Each odd cycle stays one cycle on squaring; each even cycle splits in two.
    sq = tuple(sorted((s for k in v for s in ((k//2,k//2) if k%2==0 else (k,))),reverse=True))
    u = chi(sq)
    plus, minus = divmod(t*t+u,2), divmod(t*t-u,2)
    assert plus[1]==minus[1]==0
    sym, ext = plus[0], minus[0]
    sign = (-1)**(26-len(v))
    assert sign==1 or t==0
    size += c; norm += c*t*t
    posE += c*(2*sym)**2; negE += c*(2*ext)**2; nonzero += t!=0
    sym_trivial += c*sym; ext_trivial += c*ext
    sym_sign += c*sym*sign; ext_sign += c*ext*sign
    out.writerow((' '.join(map(str,v)),c,t,sym,ext))
assert (j,size,norm,nonzero)==(2436,N,N,610)
assert (posE,negE)==energies
assert (sym_trivial,ext_trivial,sym_sign,ext_sign)==(N,0,0,N)
print(f'{j} classes, {nonzero} nonzero, {j-nonzero} zero; both signed energies match.',file=sys.stderr)
