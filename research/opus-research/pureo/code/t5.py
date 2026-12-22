import sys, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from brute_h import *
from spaces import *
rng = random.Random(5)
def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r
bad = 0
for t in range(200):
    m = rng.randint(4, 9)
    n0, lines = random_space(m, rng, tries=15, maxlen=5)
    for b in (2, 3):
        h1 = hvec_weighted_formula([1] * m, lines)
        hb = hvec_weighted_formula([b] * m, lines)
        hy = [0] * (b * (len(h1) - 1) + 1)
        for i, x in enumerate(h1): hy[b * i] = x
        q = polymul(polymul(polymul([1] * b, [1] * b), [1] * b), hy)
        if q != hb: bad += 1
print("scaling identity failures:", bad)
