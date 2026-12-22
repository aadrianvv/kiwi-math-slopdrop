#!/usr/bin/env python3
"""usage: compare.py geoms6.txt check1.out [check2.out ...]
Canonicalises the masks written by exactcheck.py (minimum over the 720 relabellings)
and compares the set of classes with the independent enumeration."""
import sys
from itertools import permutations
import numpy as np
want = np.array([int(x) for x in open(sys.argv[1])], dtype=np.uint64)
line, mask, stated, bad = [], [], [], []
for f in sys.argv[2:]:
    for l in open(f):
        w = l.split(None, 2)
        if w[1] == 'BAD':
            bad.append(l.strip()); continue
        line.append(int(w[0])); mask.append(int(w[1])); stated.append(w[2].strip())
m = np.array(mask, dtype=np.uint64)
best = np.full(len(m), 2**64-1, dtype=np.uint64)
byt = [((m >> np.uint64(8*k)) & np.uint64(255)).astype(np.int64) for k in range(8)]
for p in permutations(range(6)):
    img = [sum(1 << p[i] for i in range(6) if s >> i & 1) for s in range(64)]
    v = np.zeros(len(m), dtype=np.uint64)
    for k in range(8):
        T = np.array([sum(1 << img[8*k+j] for j in range(8) if b >> j & 1) for b in range(256)], dtype=np.uint64)
        v |= T[byt[k]]
    best = np.minimum(best, v)
u, c = np.unique(best, return_counts=True)
print('good lines', len(m), ' rejected lines', len(bad))
print('distinct line numbers', len(set(line)))
print('distinct classes certified', len(u), ' lines repeating a class', int((c-1).sum()))
print('classes in enumeration', len(want), ' distinct', len(np.unique(want)))
print('certified but not enumerated', len(np.setdiff1d(u, want)))
miss = np.setdiff1d(want, u)
print('enumerated but NOT certified', len(miss), miss[:5].tolist())
st = [(a, b) for a, b in zip(mask, stated) if b != '-']
print('stated masks', len(st), ' differing from computed mask', sum(int(b) != a for a, b in st))
order = sorted(range(len(line)), key=line.__getitem__)
b = best[order]
print('lines in increasing canonical order:', bool(np.all(b[1:] > b[:-1])))
for l in bad[:20]: print('  ', l)
ok = not bad and len(miss) == 0 and len(u) == len(want) == 199572
print('RESULT:', 'every class certified' if ok else 'INCOMPLETE')
