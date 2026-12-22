import sys, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from spaces import *
from brute_h import *
from dprime import *
rng = random.Random(1)
# formula vs brute force, simple and weighted, small
bad = 0
for t in range(300):
    m = rng.randint(4, 8)
    n0, lines = random_space(m, rng, tries=20, maxlen=5)
    check_space(n0, lines)
    w = [rng.randint(1, 3) if rng.random() < 0.5 else 1 for _ in range(m)]
    if sum(w) > 13: continue
    pt = [p for p in range(m) for _ in range(w[p])]
    hb = hvec_brute(sum(w), pt, lines)
    hf = hvec_weighted_formula(w, lines)
    if hb != hf: bad += 1; print("MISMATCH", w, lines, hb, hf)
print("formula checks done, bad =", bad)
