"""Balanced blocks (PROOF.md, section 6).  For each type (A,B) below: N=A+B points in R^{A-1} x R^B, l_1-sum distances 1,
|y_i|=rho_2 exactly, |x_i| all equal and < rho_1, where rho_1 = 69/200 and rho_1+rho_2 = 1/sqrt 2.
Prints an enclosure of e = 1/(1-|x|^2/rho_1^2)."""
from kraw import *
r1 = arb(69) / 200; r2 = 1 / arb(2).sqrt() - r1
if __name__ == '__main__':
    res = []
    for A, B in ((5, 4), (6, 5), (7, 6), (5, 5), (6, 6)):
        dims = (A - 1, B); rad = ('eq', r2 * r2)
        X = search(dims, A + B, rad, seed=1, ok=lambda X: (X[0, :A - 1] ** 2).sum() < .118)
        ok, box = certify(X, dims, rad)
        x2 = sum((v * v for v in box[0][:A - 1]), arb(0)); e = 1 / (1 - x2 / r1 ** 2)
        ok = bool(ok and x2 < r1 ** 2 and e > 5 and e < 9); res.append(ok)
        print((A, B), 'N', A + B, 'e =', e.str(8), 'certified' if ok else 'NOT CERTIFIED', flush=True)
    print('ALL CERTIFIED' if all(res) else 'FAILURE')
