#!/usr/bin/env python3
"""Tests of exactcheck.analyse: known degenerate inputs must be rejected, and the
result is compared with a dense floating-point sampling on random inputs."""
import math, random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from exactcheck import analyse, Bad, FULL
Z = [0]*5
def rej(cs, why):
    try:
        analyse(cs)
    except Bad as e:
        print('rejected as expected:', why, '->', e); return
    sys.exit('NOT REJECTED: ' + why)
up = lambda k: [k, 0, 0, 0, 0]
rej([Z, Z, up(1), up(2), up(3), up(4)], 'two identical functions')
rej([Z, [1, 1, 0, 0, 0], up(9), up(10), up(11), up(12)], 'tangency at theta=pi (t=infinity)')
rej([Z, [1, -1, 0, 0, 0], up(9), up(10), up(11), up(12)], 'tangency at theta=0')
rej([Z, [5, -3, -4, 0, 0], up(19), up(20), up(21), up(22)], 'tangency at (3/5,4/5)')
rej([Z, [1, 0, 0, 1, 0], up(9), up(10), up(11), up(12)], 'double tangency')
# three functions 0, sin, -sin... triple points: x=0 never strictly below max(sin,-sin)
rej([Z, [0, 0, 1, 0, 0], [0, 0, -1, 0, 0], up(9), up(10), up(11)], 'triple point, no slack')
# irrational tangency: 2 + 2cos2 - ... (sqrt2 cos(theta-pi/4)) : (cos+sin-?)^2 form
# (1 - cos - sin)... use f = 2 - 2 sin2 = 2(1-sin2), zero at theta = pi/4 (t = sqrt2-1)
rej([Z, [2, 0, 0, 0, -2], up(9), up(10), up(11), up(12)], 'tangency at irrational t')
rej([Z, [0, 0, 1, 0, 0], [0, 0, 2, 0, 0], up(9), up(10), up(11)], 'triple points at 0 and infinity')
# harmless triple point at theta=0: 0, sin+3(1-cos), 2 sin.  Each is the unique
# maximum of the three on some arc, so no closure relation depends on the tie.
assert analyse([Z, [3, -3, 1, 0, 0], [0, 0, 2, 0, 0], up(9), up(10), up(11)])
print('harmless triple point accepted')

def sampled(cs, n=4000):
    fam = {0, FULL}
    for k in range(n):
        t = 2*math.pi*(k+.37)/n
        b = (1, math.cos(t), math.sin(t), math.cos(2*t), math.sin(2*t))
        v = [sum(x*y for x, y in zip(c, b)) for c in cs]
        s = 0
        for x in sorted(range(6), key=v.__getitem__):
            s |= 1 << x; fam.add(s)
    while True:
        new = {a & b for a in fam for b in fam} - fam
        if not new: break
        fam |= new
    return sum(1 << s for s in fam)
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
same = diff = r = 0
for _ in range(400):
    B = random.choice([2, 5, 30, 300])
    cs = [Z] + [[random.randint(-B, B) for _ in range(5)] for _ in range(5)]
    try:
        m = analyse(cs)
    except Bad:
        r += 1; continue
    if m == sampled(cs): same += 1
    else:
        diff += 1
        # sampling can only miss narrow arcs: its family must be a subfamily
        assert sampled(cs) & ~m == 0, cs
        assert sampled(cs, 200000) == m, cs
print('random: agree %d, agree only after finer sampling %d, rejected %d' % (same, diff, r))
