"""Floating sanity check that Prop. 2.7 delivers the conjecture: over delta_1..delta_d >= 0 with sum 1 and Hibi's inequalities,
min sum delta_i C_{r,d-i} equals N_{r,d}, for all 3<=d<=20, 1<=r<=d-2.   python lp_prop27.py"""
import numpy as np
from scipy.optimize import linprog
w = 0; n = 0
for d in range(3, 21):
    C = {}
    for i in range(d):
        p = [1]
        for l in range(d):
            c = i - l; q = [0]*(len(p) + 1)
            for j, x in enumerate(p): q[j] += c*x; q[j+1] += x
            p = q
        C[i] = p
    A = []
    for i in range((d - 1)//2 + 1):
        row = np.zeros(d)                     # delta_d+..+delta_{d-i} <= delta_1+..+delta_{i+1}
        for j in range(i + 1): row[d - 1 - j] += 1; row[j] -= 1
        A.append(row)
    for r in range(1, d - 1):
        c = np.array([C[d - i][r] for i in range(1, d + 1)], dtype=float); s = abs(c).max()
        N = min(C[i][r] for i in range(d//2, d - 1))
        R = linprog(c/s, A_ub=np.array(A), b_ub=np.zeros(len(A)), A_eq=np.ones((1, d)), b_eq=[1], method='highs')
        assert R.success; w = max(w, abs(R.fun - N/s)); n += 1
print("pairs", n, "largest |LP minimum - N|/max|C| =", w)
