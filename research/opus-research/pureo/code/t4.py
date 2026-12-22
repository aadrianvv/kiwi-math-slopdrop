import sys, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from brute_h import *
w = [1, 2, 2, 2]; lines = [set(c) for c in itertools.combinations(range(4), 2)]
pt = [p for p in range(4) for _ in range(w[p])]
print(hvec_brute(7, pt, lines), hvec_weighted_formula(w, lines))
# all simple linear spaces on 7 points: h depends on line sizes; enumerate numeric multisets with sum C(l,2)=21
from math import comb
res = set()
def rec(rem, top, cur):
    if rem == 0:
        res.add(tuple(cur)); return
    for l in range(min(top, 6), 1, -1):
        if comb(l, 2) <= rem:
            rec(rem - comb(l, 2), l, cur + [l])
rec(21, 6, [])
from dprime import hvec_from_lines
hs = {tuple(hvec_from_lines(7, list(c))) for c in res}
print("target in simple-space h-vectors (even numerically admissible ones)?", (1,3,6,7,3) in hs)
