"""Floating-point check of Lemma 5 of PROOF.md (illustration), n=3, L=4, h^2=3/7. S = slab volume = |K| - 2 cap.
Prints [D^2 S(1)[P4,1]]_4 against -2*c_2 (slab = -2 cap), the zeros for modes 10, 12, a control (mode 6), and the predicted y0/eps."""
import numpy as np
from numpy.polynomial.legendre import legval,leggauss
from check_slab3 import slab,h
x,w=leggauss(14); th=np.arccos(x)
P=lambda l:np.eye(13)[l]
co=lambda f,l:(2*l+1)/2*(f*legval(x,np.eye(l+1)[l])*w).sum()
S=lambda c:slab(c,th,60,64)
one=P(0)
def D2(f,g,e=2e-3): return (S(one+e*(f+g))-S(one+e*(f-g))-S(one-e*(f-g))+S(one-e*(f+g)))/(4*e*e)
def D1(f,e=1e-3): return (S(one+e*f)-S(one-e*f))/(2*e)
for l in (2,4,6,8,10): print("multiplier of degree",l,":",round(co(D1(P(l)),l),7))
# W_3 (Gegenbauer lambda=3/2, normalised) = P_4'/10; cap derivative = 2*pi*(1-h^2)*W_3(h)/2
W3p=np.polynomial.legendre.Legendre.basis(4).deriv(2)(h)/10
varpi=-2*(2*np.pi*(1-h*h)/2*(-h)*W3p)
crit=co(D2(P(4),P(0)),4); print("[D2S(P4,1)]_4 =",crit," formula",varpi)
for l in (6,8,10,12): print("[D2S(P4,P%d)]_4 ="%l,co(D2(P(4),P(l)),4))
q=co(D2(P(4),P(4)),4); print("[D2S(P4,P4)]_4 =",q," predicted y0/eps -> ",-q/(2*crit))
