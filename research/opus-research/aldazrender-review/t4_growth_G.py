"""Growth of the contour solution G for data xi^(2k) on the parabola (kap=0), and identification of G-poly with a
residue sum over the Dirichlet resonances lam=-((m+1/2)pi)^2."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from t3_parabola_line import *
mp.mp.dps=60
f=mp.mpf
# residue check: L_k[ cosh(sqrt(l) r)/cosh(sqrt l) cos(sqrt(l) xi) ] = Taylor coefficient + sum of residues at the poles
n,k=0,1; K=mp.mpf(4); xi,r=f('0.7'),f('0.3'); m0=moments(0,k,0)[0][2]
S=mp.mpf(0)
for m in range(60):
    w=(m+mp.mpf(1)/2)*mp.pi; l=-w*w     # d/dl cosh(sqrt l)=sinh(s)/(2s), s=iw -> sin(w)/(2w)
    Tj=mp.fsum((-l/K)**a/mp.factorial(a) for a in range(k+1))
    S+=mp.cos(w*r)*mp.cosh(w*xi)*2*w/mp.sin(w)*mp.exp(l/K)*Tj*l**(-k-1)
print("G - poly from residues:",mp.nstr(m0*S,14)," (quadrature: -1.336175091637828)")
grid=[(f(a),f(b),f(0)) for a in (0,.5,1) for b in (0,.5,1,1.5)]
fg=[(Fr(a),Fr(b),Fr(0)) for a in (0,.5,1) for b in (0,.5,1,1.5)]
for k in (1,2,4,6,8,12,16):
    mp.mp.dps=40+6*k
    g=G(0,k,0,grid,C1=2); v=max(abs(a) for a in g); w=max(abs(poly(0,k,0,*q)) for q in fg)
    tr=max(abs(g[i]-grid[i][0]**(2*k)) for i in range(len(grid)) if grid[i][1]==1)
    N=2*k; print("N=%2d max|G|=%s |G|^(1/N)=%.4f | poly ^(1/N)=%.4f | trace err %s"%(N,mp.nstr(v,6),float(v**(mp.mpf(1)/N)),math.exp(math.log(w)/N),mp.nstr(tr,2)),flush=True)
