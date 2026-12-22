"""Ball-arithmetic verification of the finitely many inequalities used in section 5 (Theorem C, case a >= 2, b >= a+3) and section 7.
All lengths are divided by nu = 1/c; nu runs over [0,1/3] (all c >= 3 at once, including the limit) and nu = 1/2 (c=2)."""
from flint import arb, ctx
ctx.prec = 80
def ball(lo, hi): lo, hi = arb(lo), arb(hi); return (lo + hi) / 2 + (hi - lo) / 2 * arb(0, 1)
def consts(nu):
    """w/nu, w'/nu, g/nu for c = 1/nu"""
    h = (1 - nu).sqrt(); m = nu / (1 + nu); h1 = (1 - m).sqrt(); G = ((h * h + h1 * h1) / 2).sqrt()
    return 1 / (1 + h), 1 / ((1 + nu) * (1 + h1)), (1 + 1 / (1 + nu)) / (2 * (1 + G))
def rt(x): return x.sqrt() if x > 0 else (ball(0, x.abs_upper()).sqrt() if x.contains(0) else 1 / arb(0))
def ell(K, s, u, t, v):
    """distance (over nu) forced in X between a group of kind s in 'S','T' with parameter u = 1/n and one of kind t with v"""
    w, w1, g = K; W = {'S': w, 'T': w1}; lead = g if s != t else W[s]
    return lead - rt((W[s] ** 2 * (1 - u) + W[t] ** 2 * (1 - v)) / 2)
def boxes(a, b, n): a, b = arb(a), arb(b); return [ball(a + (b - a) * i / n, a + (b - a) * (i + 1) / n) for i in range(n)]
third = arb(1) / 3; half = arb(1) / 2
NU3 = boxes(0, third, 60)

def check_I(nus, beta, n):
    """for all u1,u2 in [0,1/2]: l_1T > 0, l_2T > 0 and l_1T + l_2T > l_12   (T = beta clusters of size c+1)"""
    U = boxes(0, half, n); v = arb(1) / beta; lo = None
    for nu in nus:
        K = consts(nu)
        L = [ell(K, 'S', u, 'T', v) for u in U]
        if not all(x > 0 for x in L): return False
        for i, u in enumerate(U):
            for j in range(i + 1):
                if not L[i] + L[j] - ell(K, 'S', u, 'S', U[j]) > 0: return False
    return True

def tri(K, groups):
    q = [(s, 1 / arb(n) if isinstance(n, int) else 1 / n) for s, n in groups]
    d = [ell(K, *q[1], *q[2]), ell(K, *q[0], *q[2]), ell(K, *q[0], *q[1])]
    return all(bool(x > 0) for x in d) and all(bool(d[i] + d[j] - d[k] > 0) for i, j, k in ((0, 1, 2), (0, 2, 1), (1, 2, 0)))
def sub(lo, hi, groups, depth=0):
    """strict triangle inequalities for all nu in [lo,hi], by bisection"""
    if tri(consts(ball(lo, hi)), groups): return True
    if depth > 14: return False
    m = (lo + hi) / 2; return sub(lo, m, groups, depth + 1) and sub(m, hi, groups, depth + 1)

S, T = 'S', 'T'
small3 = [((S, 1), (T, i), (T, j)) for i, j in ((2, 2), (2, 3), (3, 3))] + \
         [((S, 2), (T, i), (T, j)) for i, j in ((1, 2), (2, 2), (2, 3), (3, 3))] + \
         [((S, 3), (T, i), (T, j)) for i, j in ((1, 2), (2, 2), (2, 3), (3, 3))]
def eff(R, c): w = 1 - (1 - 1 / arb(c)).sqrt(); return 1 / (1 - 2 * arb(R + ' +/- 2e-12') ** 2 / w ** 2)
# x-radii of the certified special blocks of the two-summand paper (enclosures of radius 1e-12 there)
E = {2: eff('0.189259192425332149', 2), 3: eff('0.108527331653315501', 3), 4: eff('0.0791485793961206549', 4), 6: eff('0.0514206359426071001', 6)}
small2 = [((S, 1), (T, i), (T, j)) for i, j in ((2, 2), (2, 3), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5))] + \
         [((S, 2), (T, i), (T, j)) for i, j in ((1, 2), (2, 2), (2, 3))] + \
         [((S, 3), (T, i), (T, j)) for i, j in ((1, 2), (2, 2), (2, 3))]
if __name__ == '__main__':
    r = []
    r.append(check_I(NU3, 6, 24)); print('(I) c>=3, beta<=6, n1,n2>=2:', r[-1], flush=True)
    r.append(check_I([half], 4, 64)); print('(I) c=2, beta<=4, n1,n2>=2:', r[-1])
    for q in small3: r.append(sub(arb(0), third, q)); print('c>=3', q, r[-1], flush=True)
    for q in small2: r.append(tri(consts(half), q)); print('c=2 ', [(s, n if isinstance(n, int) else n.str(6)) for s, n in q], r[-1])
    # l_12 < l_1T + l_2T for S-groups 1 and 2, T-group 2 (the other two inequalities are proved in the text)
    def f(K, b): return ell(K, S, arb(1), T, arb(1) / b) + ell(K, S, half, T, arb(1) / b) - ell(K, S, arb(1), S, half)
    r.append(all(bool(f(consts(nu), 2) > 0) for nu in NU3 + [half])); print('S1,S2,T2', r[-1])
    for c in E: r.append(bool(E[c] > 2 and E[c] < 8)); print('e_%d =' % c, E[c].str(8), r[-1])
    # Theorem D: g^2 - w^2/2 - w'^2 (1-1/beta)/2 >= w^2/1000 in all needed cases
    def k0(K, b): w, w1, g = K; return g * g - w * w / 2 - w1 * w1 * (1 - 1 / arb(b)) / 2 - w * w / 1000
    r.append(all(bool(k0(consts(nu), 6) > 0) for nu in NU3) and bool(k0(consts(half), 4) > 0)); print('constant 1/1000 in Theorem D:', r[-1])
    print('ALL TRUE' if all(r) else 'FAILURE')
