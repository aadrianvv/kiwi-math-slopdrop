"""Check each listed point set: distinct nonzero in F2^7, rank 7, triangle-free, nonaffine (no linear functional is 1 on all points)."""
import sys
for fn in sys.argv[1:]:
    bad = 0; cnt = 0
    for l in open(fn):
        a = list(map(int, l.split()))
        if not a: continue
        cnt += 1; s = set(a)
        ok = len(s) == len(a) and all(0 < x < 128 for x in a)
        b = []
        for x in a:
            for y in b: x = min(x, x ^ y)
            if x: b.append(x)
        ok &= len(b) == 7
        ok &= not any((x ^ y) in s for i, x in enumerate(a) for y in a[i+1:])
        affine = any(all(bin(v & x).count('1') % 2 == 1 for x in a) for v in range(1, 128))
        ok &= not affine
        bad += not ok
    print(fn.split('/')[-1], cnt, 'bad', bad)
