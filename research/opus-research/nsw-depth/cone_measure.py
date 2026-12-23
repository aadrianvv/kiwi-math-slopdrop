"""Exploration (floating point): the cone (Lomax/Pareto) measure X=E/G on the orthant, s=-1/a.
Upper bound for its maximal depth from the covering {x_i>=b/d} (mass (1+b/d)^-a) and {sum x_i<=b}
(mass P(B<=b/(1+b)), B~Beta(d,a)), balanced over b; and the d->oo limit c=P(Gamma(a)>=1/(c^{-1/a}-1))."""
from scipy.stats import beta, gamma
from scipy.optimize import brentq
import math
def cd(d,a):
    f=lambda lb:(1+math.exp(lb)/d)**(-a)-beta.cdf(math.exp(lb)/(1+math.exp(lb)),d,a)
    lb=brentq(f,-30,min(600,30+30/a)); return (1+math.exp(lb)/d)**(-a)
def clim(a): return brentq(lambda c: c-gamma.sf(1/(c**(-1/a)-1),a),1e-9,1-1e-9)
kappa=lambda a:(a/math.e)**a/math.gamma(a)
print("a=1/|s|   d=1     d=2     d=3     d=10    d=100   limit   | lower bound (a/e)^a/Gamma(a) (a<=1), 1/e (a>=1)")
for a in (.05,.1,.25,.5,.75,1,2,5,50,500):
    print(f"{a:7}",*(f"{cd(d,a):.4f} " for d in (1,2,3,10,100)),f"{clim(a):.4f}  | {kappa(a) if a<=1 else 1/math.e:.4f}")
