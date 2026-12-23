# Exact table (python-flint, rational arithmetic).  Usage: python table.py
# Checks for n<=40, degree<=150, and for n<=6, degree<=400: coefficient of t^n is -1, all others < 1 in modulus;
# also a_{n,n+m} = -h_m for 0<=m<=n (m<=20).
from flint import fmpq_series, fmpq, ctx
def run(N, D):
    ctx.cap = D + 1
    t = fmpq_series([0, 1]); x = fmpq_series([-1]); best = (0, 0, 0); xs = {}
    for n in range(1, N + 1):
        x = (t * x).exp() - 1
        c = [x[k] for k in range(D + 1)]
        assert all(v == 0 for v in c[:n]) and c[n] == -1
        k = max((k for k in range(D + 1) if k != n), key=lambda k: abs(c[k]))
        assert abs(c[k]) < 1
        best = max(best, (float(abs(c[k])), n, k)); xs[n] = c
    if N >= 40:
        h = [-xs[20][20 + m] for m in range(21)]
        assert all(xs[n][n + m] == -h[m] for n in range(1, N + 1) for m in range(min(n, 20) + 1) if n + m <= D)
        print("h =", [str(v) for v in h[:9]])
    print(f"n<={N}, degree<={D}: largest |coefficient| apart from t^n: {best[0]:.6f} at n={best[1]}, t^{best[2]}")
run(40, 150)
run(6, 400)
