"""Brute-force h-vector of M = N^* (N simple or weighted rank 3) from the definition:
independent sets of M are complements of spanning sets of N."""
import itertools
from math import comb

def rank_N(S, lines_of_pair, n):
    # S frozenset of elements of N (elements = points with multiplicity handled by caller)
    pass

def hvec_brute(n, point_of, lines):
    """n elements; point_of[e] = point id; lines = list of sets of point ids (all rank-2 flats).
    rank of a set: 0 empty, 1 if one point, 2 if contained in a line, else 3."""
    line_list = [frozenset(L) for L in lines]
    f = [0] * (n + 1)  # f[i] = number of independent i-sets of M
    for mask in range(1 << n):
        comp = [e for e in range(n) if not (mask >> e) & 1]
        pts = {point_of[e] for e in comp}
        if len(pts) <= 2:
            continue
        if any(pts <= L for L in line_list):
            continue
        f[bin(mask).count('1')] += 1
    d = n - 3
    h = [0] * (d + 1)
    for i in range(d + 1):
        for j in range(i + 1):
            h[i] += (-1) ** (i - j) * comb(d - j, i - j) * f[j]
    return h

def hvec_weighted_formula(weights, lines):
    """h from numerator 1 - sum_L y^{n-w(L)} + sum_p (d_p-1) y^{n-a_p} + D y^n."""
    n = sum(weights)
    s = n - 3
    d = [0] * len(weights)
    for L in lines:
        for p in L:
            d[p] += 1
    def C2(x):
        return x * (x - 1) // 2 if x >= 2 else 0
    h = []
    for deg in range(s + 1):
        j = s - deg
        val = comb(deg + 2, 2)
        val -= sum(C2(sum(weights[p] for p in L) - 1 - j) for L in lines)
        val += sum((d[p] - 1) * C2(weights[p] - 1 - j) for p in range(len(weights)))
        h.append(val)
    return h
