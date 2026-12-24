import itertools, random
from math import prod, comb

def box(V):
    return itertools.product(*[range(v + 1) for v in V])

def p(V, k):
    return sum(1 for v in box(V) if sum(v) == k)

def nint(V):
    return sum(V)

def D(V, k):
    n = nint(V)
    return (p(V, k) - p(V, k + 1)) if 2 * k >= n else 0

def lo(a, R, k):
    return max(k - a, nint(R) + a - k)

def Fsum(f, i, j):
    return sum(f(s) for s in range(i, j + 1)) if i <= j else 0

random.seed(20240607)
bad = {}
def note(tag, V, a, k, extra=""):
    bad.setdefault(tag, []).append((V, a, k, extra))

trials = 0
for _ in range(600):
    r = random.randint(0, 3)
    R = [random.randint(0, 4) for _ in range(r)]
    a = random.randint(0, 4)
    V = R + [a]
    trials += 1
    for k in range(-2, nint(V) + 3):
        # equation (1)  [D_cons_Icc]
        eq1 = Fsum(lambda s: D(R, s), lo(a, R, k), k)
        if D(V, k) != eq1:
            note("D_cons_Icc", V, a, k, f"{D(V,k)} vs {eq1}")
        # nonnegativity  [D_nonneg]
        if D(V, k) < 0:
            note("D_nonneg", V, a, k)
        # support  [D_pos_iff]
        rhs = (2 * k >= nint(V)) and (k <= nint(V)) and all(x <= k for x in V)
        if (0 < D(V, k)) != rhs:
            note("D_pos_iff", V, a, k, f"{D(V,k)} vs {rhs}")
    # log-concavity  [D_lc]
    for x in range(-2, nint(V) + 3):
        for y in range(x, nint(V) + 3):
            if D(V, x - 1) * D(V, y) > D(V, x) * D(V, y - 1):
                note("D_lc", V, a, (x, y))
    # nested comparison (3)  [D_mono], with C <= V coordinatewise
    C = [random.randint(0, v) for v in V]
    d = nint(V) - nint(C)
    for k in range(-2, nint(C) + 3):
        if D(C, k) > D(V, k + d):
            note("D_mono", V, a, (C, k), f"{D(C,k)} > {D(V,k+d)}")
    # interval comparisons S1, S2 for f = D of an arbitrary box
    W = [random.randint(0, 5) for _ in range(random.randint(0, 3))]
    f = lambda s: D(W, s)
    for i in range(-3, nint(W) + 4):
        for j in range(i - 1, nint(W) + 4):
            if Fsum(f, i + 1, j - 1) * Fsum(f, i - 1, j + 1) > Fsum(f, i, j) ** 2:
                note("F_mul_S1", W, None, (i, j))
            if i <= j and Fsum(f, i - 1, j - 1) * Fsum(f, i + 1, j + 1) > Fsum(f, i, j) ** 2:
                note("F_mul_S2", W, None, (i, j))

# the §4 assembly inputs: equation (5), the gain formulas and the shape of S
for _ in range(300):
    r = random.randint(0, 3)
    A = [random.randint(0, 4) for _ in range(r)]
    B = [random.randint(0, 4) for _ in range(r)]
    A.append(random.randint(0, 4))
    B.append(random.randint(0, 4))
    e = nint(A)
    if e != nint(B):
        continue
    # intersection of boxes  [box_inter]
    C = [min(x, y) for x, y in zip(A, B)]
    inter = set(box(A)) & set(box(B))
    if inter != set(box(C)):
        note("box_inter", A, None, B)
    for k in range(0, e + 1):
        # additive completion (5)  [hrank_eq]
        h = sum(1 for v in set(box(A)) | set(box(B)) if sum(v) == k)
        if h != p(A, k) + p(B, k) - p(C, k):
            note("hrank_eq", A, None, (B, k))
        # the S-steps  [S_step_lower, S_step_upper, p_gain_upper, p_gain_lower]
        if 2 * k + 1 >= nint(C) and p(C, k) - p(C, k + 1) != D(C, k):
            note("p_gain_upper", C, None, k)
        if 2 * k + 2 <= nint(C) and p(C, k + 1) - p(C, k) != D(C, nint(C) - k - 1):
            note("p_gain_lower", C, None, k)
        if 2 * k + 2 <= e:
            gain = (p(A, k + 1) + p(B, k + 1)) - (p(A, k) + p(B, k))
            rhs = D(A, e - k - 1) + D(B, e - k - 1)
            if gain != rhs:
                note("S_step_lower", A, None, (B, k))
            strict = gain > 0
            dom = all(x <= e - k - 1 for x in A) or all(x <= e - k - 1 for x in B)
            if strict != dom:
                note("S_strict_lower", A, None, (B, k))
        if 2 * k >= e and k <= e:
            drop = (p(A, k) + p(B, k)) - (p(A, k + 1) + p(B, k + 1))
            if drop != D(A, k) + D(B, k):
                note("S_step_upper", A, None, (B, k))
            strict = drop > 0
            dom = all(x <= k for x in A) or all(x <= k for x in B)
            if strict != dom:
                note("S_strict_upper", A, None, (B, k))
            if (drop == 0) != (not dom):
                note("S_flat_upper", A, None, (B, k))

# the sliding regime of the ratio comparison (4)  [D_ratio_sliding, F_mul_shift_Icc]
for _ in range(300):
    r = random.randint(0, 3)
    R = [random.randint(0, 4) for _ in range(r)]
    a = random.randint(0, 4)
    C = R + [a]
    A = R + [a + 1]
    n = nint(R)
    for k in range(-2, nint(A) + 3):
        if n + 2 * a + 2 <= 2 * k and n + 2 * a + 2 <= 2 * (k + 1):
            if D(C, k + 1) * D(A, k) > D(C, k) * D(A, k + 1):
                note("D_ratio_sliding", R, a, k)
        # F_mul_shift_Icc for f = D of an arbitrary box
        W = [random.randint(0, 5) for _ in range(random.randint(0, 3))]
        f = lambda s: D(W, s)
        for i in range(-3, nint(W) + 4):
            for j in range(i, nint(W) + 4):
                if f(i) * Fsum(f, i + 1, j + 1) > f(i + 1) * Fsum(f, i, j):
                    note("F_mul_shift_Icc", W, None, (i, j))

# Lemma 4 (4) for a single-coordinate pair, all degrees  [D_ratio_pair]
for _ in range(400):
    r = random.randint(0, 3)
    R = [random.randint(0, 4) for _ in range(r)]
    a = random.randint(0, 4)
    C = R + [a]
    A = R + [a + 1]
    for k in range(-2, nint(A) + 3):
        for l in range(k, nint(A) + 3):
            if D(C, l) * D(A, k) > D(C, k) * D(A, l):
                note("D_ratio_pair", R, a, (k, l))

# Explicit type-three sharpness witness  [rankDrop_sharpE_802/803, rankDrop3_sharp_802/803]
# A=x^804 y^413 Z, B=x^413 y^804 Z, E=(z1...z5)^248, |Z|=23.
# On the flat range the three-box drop is D_E(k)-2^23.  With t=1240-k,
# D_E(k)=rank5(t)-rank5(t-1), where the bounded five-chain rank has only
# the zero and one upper-bound-violation terms for these t.
def rank5(t):
    if t < 0:
        return 0
    return comb(t + 4, 4) - 5 * comb(t - 248 + 3, 4)

def drop5(t):
    return rank5(t) - rank5(t - 1)

sharp_drops = []
for k, expected_E, expected_h in [(802, 8390860, 2252), (803, 8385005, -3603)]:
    t = 1240 - k
    dE = drop5(t)
    direct = comb(t + 3, 3) - 5 * comb(t - 248 + 2, 3)
    if dE != expected_E or direct != expected_E:
        note("rankDrop_sharpE", [804, 413] + [1] * 23, 248, k, f"{dE}, {direct} vs {expected_E}")
    dh = dE - 2**23
    if dh != expected_h:
        note("rankDrop3_sharp", [804, 413] + [1] * 23, 248, k, f"{dh} vs {expected_h}")
    sharp_drops.append(dh)
if not (sharp_drops[0] > 0 and sharp_drops[1] < 0):
    note("ranked_type_three_nonunimodal", [804, 413] + [1] * 23, 248, (802, 803), str(sharp_drops))

print(f"boxes tested: {trials}")
if bad:
    for k, v in bad.items():
        print("FAIL", k, len(v), v[:3])
else:
    print("all statement cross-checks passed: equation (1), D_nonneg, D_pos_iff, D_lc, D_mono, F_mul_S1, F_mul_S2, box_inter, equation (5), the gain formulas, the S-steps, F_mul_shift_Icc, Lemma 4 (4), and the explicit type-three sharpness drops")
