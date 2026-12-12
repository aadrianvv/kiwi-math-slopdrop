from flint import arb as A, arb_series as S, ctx
import math

ctx.prec = 220


def init(n):
    global N, U, V, F, E
    N = n
    ctx.cap = n + 4
    U = S([0] + [A(1) / (i * (i + 1)) for i in range(1, n + 4)])
    V = S([0] + [A(1) / i for i in range(1, n + 4)])
    F = [A(1) / math.factorial(i) for i in range(n)]
    E = A(0, "1e-19")


def ev(p, t, k=0):
    z = A(0)
    for i in reversed(range(N)):
        z = z * t - p[i + 1 + k] * F[i]
    return z + E


def ab(p):
    return S([abs(x) for x in p.coeffs()])


def check(s, y, a, t, dbg=False):
    d = (-s).exp()
    c = 1 - d
    for i in range(4):
        P = (-a * U - c * V).exp()
        X = -d * U
        D = ev(P, t)
        T = ev(P, t, 1)
        TT = ev(P, t, 2)
        B = ev(P * X, t)
        BT = ev(P * X, t, 1)
        a = (a - d * D / B).mid()
        t = (t - (T - BT * D / B) / TT).mid()
    P = (-a * U - c * V).exp()
    r = (ev(-P * V * d, t) / ev(P * X, t)).mid()
    Y = -d * (V - r * U)

    def run(x, h):
        e = (ab(X) * x + ab(Y) * y).exp()

        def bound(p):
            b = (ab(p * X) * x + ab(p * Y) * y) * e
            return S([p[i] + A(0, b[i].abs_upper()) for i in range(N + 3)])

        p = bound(P)
        px = bound(P * X)
        py = bound(P * Y)
        t1 = A(t, h)
        tt = ev(p, t1, 2)
        xt = ev(px, t1, 1)
        yt = ev(py, t1, 1)
        xx = ev(bound(P * X * X), t1)
        xy = ev(bound(P * X * Y), t1)
        yy = ev(bound(P * Y * Y), t1)
        D = ev(P, t)
        T = ev(P, t, 1)
        dx = ev(P * X, t) + A(0, x) * xx + A(0, y) * xy + A(0, h) * xt
        dy = ev(P * Y, t) + A(0, x) * xy + A(0, y) * yy + A(0, h) * yt
        z = dy / dx
        tests = [
            -dx,
            tt,
            h * tt - abs(T) - x * abs(xt) - y * abs(yt),
            -x * dx
            - abs(D)
            - abs(ev(P * Y, t)) * y
            - abs(T) * h
            - (y * y * abs(yy) + 2 * y * h * abs(yt) + h * h * abs(tt)) / 2,
            (yt - z * xt) ** 2 / tt - yy + 2 * z * xy - z * z * xx,
        ]
        if dbg:
            print(
                "at",
                float(s),
                float(a),
                float(t),
                float(r),
                "xhy",
                *map(float, [x, h, y]),
                "tests",
                *[float(z.lower()) for z in tests],
                "Hessian",
                *[z.str(4) for z in [xx, xy, yy, xt, yt, tt, dx, dy]]
            )
        aa = A(a, d * (x + abs(r) * y))
        cc = A(c, d * y)
        if not (aa > 0 and aa + cc < 3 and abs(r) < 40 and t > h):
            return False
        if not (aa + cc < 2):
            if not (-p[3] < 0 or -p[4] + (aa + cc - 2) * p[3] / aa > 0):
                return False
        end = t + h
        assert 3 * end < N and 10**5 * (N + 4) ** 5 * end**N / math.factorial(
            N
        ) < A("1e-19")
        return all(i > 0 for i in tests)

    return run(y / 4, y * 4), a, t, r


def main():
    a = A("2.30")
    t = A("5.27")
    for i in range(2500):
        if i % 100 == 0:
            print("block", i // 100, flush=True)
            init(120 + 7 * (i // 100))
        s = A(2 * i + 1) / 125
        ok, a, t, r = check(s, A(81) / 10000, a, t)
        if not ok:
            check(s, A(81) / 10000, a, t, True)
            raise ArithmeticError(i)
    print("PASS")


if __name__ == "__main__":
    main()
