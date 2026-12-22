"""Independent floating-point checks for the referee report (not a proof)."""
import numpy as np, math
rng=np.random.default_rng(7)
# A. Cauchy transform bounds for thin strips / combs G in B(0,1), density 1/1600, by the exact
#    boundary (Green) formula: int_P dA(w)/(w-z) = -(1/2i) oint_{dP} conj(w-z)/(w-z) dw  up to orientation,
#    checked against the disc first.
def poly_ct(P,z):
    """(1/pi) int_P dA/(z-w), polygon P counterclockwise, z off the boundary; exact edge antiderivative."""
    tot=0
    for a,b in zip(P,np.roll(P,-1)):
        d=b-a; k=np.conj(d)/d; c=np.conj(a-z)-k*(a-z)
        tot=tot+np.conj(d)+c*np.log((b-z)/(a-z))
    # Green: oint conj(w-z)/(w-z) dw = 2i int dA/(w-z)
    return -tot/(2j*np.pi)
Q=np.exp(2j*np.pi*np.arange(600)/600)
z=np.array([.3+.2j,.9j,2.1+0j]); print("disc check",abs(poly_ct(Q,z)-np.array([np.conj(z[0]),np.conj(z[1]),1/z[2]])).max())
worst=[0,0,9]
for t in range(40):
    y=rng.uniform(-.9,.9); L=math.sqrt(1-y*y); h=math.pi/1600/(2*L)   # full chord strip, density 1/1600
    P=np.array([-L-1j*h/2,L-1j*h/2,L+1j*h/2,-L+1j*h/2])+1j*y
    z=np.concatenate([(.95+.05*rng.random(60))*np.exp(2j*np.pi*rng.random(60)), rng.uniform(0,3,120)*np.exp(2j*np.pi*rng.random(120)),
        rng.uniform(-1.05,1.05,40)*L+1j*(y+h*rng.uniform(-.45,.45,40))])
    full=np.where(abs(z)<1,np.conj(z),1/z); f=abs(full-poly_ct(P,z)); d=abs(z)
    worst=[max(worst[0],f.max()),max(worst[1],f[d>=2].max()),min(worst[2],f[(d>=.95)&(d<=1)].min())]
print("strip: sup, sup far, min ring",worst); assert worst[0]<1.05 and worst[1]<.55 and worst[2]>.9
# B. Horn G={x>0,|y|<e^-x}: log p(R) <= log(8/pi)-pi*int dx/theta (Ahlfors); Lemma 1 bound must lie above it,
#    and the conclusion of Lemma 2 (area <= C p^(1/2)) must FAIL as R grows (inclusion is false by Feldman 1.5).
for R in (3,5,7,9,11):
    lp=math.log(8/math.pi)-math.pi*(math.exp(R)-math.exp(1))/2
    l=math.sqrt(2*2*math.exp(-(R-1))/math.pi); lem=math.log(4)-math.log(2)/l
    area=math.log(2*math.exp(-R-3)*(1-math.exp(-4)))
    print(R,"log p<=%.3g Lemma1 log-bound %.3g log area %.3g => needed log C>= %.3g"%(lp,lem,area,area-lp/2)); assert lp<=lem
# C. Actual recursion with exact arithmetic of logs (no slack), any S>=S0: A_{n+1}/target
b=1/math.log(1/.55); assert b*math.log(7/6)<.26
for S in (1e8,1e9,1e10):
    for n in range(1,40):
        la=-(n-2)*math.log(64)-math.log(S); l=math.sqrt(2/math.pi)*math.exp(la/2)
        lq=math.log(4)-math.log(2)*2.**-n/l; ln=50+2*math.log(S+4)+math.log(36)+n*math.log(4)+lq/2
        assert lq<=0 and ln<=-n*math.log(64)-math.log(S)
print("all ok")
