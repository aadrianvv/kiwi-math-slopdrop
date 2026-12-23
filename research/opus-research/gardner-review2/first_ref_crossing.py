"""first referee's R^3 body q+q''=k(0.02+sin^28 w), q(0)=1, q'(0)=q'(pi/2)=0, crossing claimed at a=1.60322979: test with this folder's operator"""
from full3 import *; from scipy.interpolate import BarycentricInterpolator as BI
x,w=np.polynomial.legendre.leggauss(60); K=lambda s:.02+np.sin(s)**28
k=1/((PI/4)*w@(np.sin((x+1)*PI/4)*K((x+1)*PI/4)))
class F1(Family):
    def __init__(s,a): s.a=a
    def qp(s,om):
        o=np.atleast_1d(om)[:,None]; u=(x+1)/2*o; W=w*o/2; q=np.cos(o[:,0])+k*(np.sin(o-u)*K(u)*W).sum(1); p=-np.sin(o[:,0])+k*(np.cos(o-u)*K(u)*W).sum(1); return q,p,k*K(o[:,0])-q
for n in(32,40,48): print(n,[(a,int(info(F1(a),4,n,6)[0])) for a in(1.2,1.5,1.59,1.6,1.605,1.61,1.7,2.,3.)],flush=True)
