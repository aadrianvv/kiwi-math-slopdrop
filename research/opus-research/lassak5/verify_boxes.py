#!/usr/bin/env python3
"""Rigorous branch-and-bound for Lemmas 9 and 10 of PROOF.md (python-flint / Arb ball arithmetic).

Variables e1,e2,e3,mu >= 0:  phi_i = pi/3 - e_i (three largest angles, e1<=e2<=e3),
mu = sum of all other angles, E = mu-e1-e2-e3 = Phi-pi in [0, 0.1132].
All box endpoints are exact dyadic rationals; every function is evaluated at endpoints
only, through monotonicity (documented below), in ball arithmetic.
A box is DISCARDED if it violates a constraint, ACCEPTED if the inequality is certified,
otherwise bisected.  The run succeeds iff no box remains.   usage: verify_boxes.py P | I
"""
import sys
from flint import arb, ctx
ctx.prec = 64
PI = arb.pi(); P3 = PI/3
S0 = (arb(1)/3).asin()/2                 # s0 = (1/2) arcsin(1/3)
K  = 3*(arb(1)/3).asin()                 # 1.0195.. = 6 s0
EMAX = arb("0.1132"); X0 = arb("2.12")
def lo(a): return a.lower()
def hi(a): return a.upper()
def x_(p):  t = (p/2).tan(); return 3*t*t            # increasing on [0,pi/3]
def S_(p):                                           # concave, S(0)=S(pi/3)=0
    c = p.cos()
    return p - 4*(c.sqrt().acos())/3
def amax(*a):
    m = hi(a[0])
    for b in a[1:]:
        b = hi(b)
        if b > m: m = b
    return m
def amin(*a):
    m = lo(a[0])
    for b in a[1:]:
        b = lo(b)
        if b < m: m = b
    return m
def pos(a): return arb(amax(a, arb(0)))         # upper bound for max(a,0)
def posl(a): return arb(lo(a)) if a > 0 else arb(0)  # lower bound for max(a,0)

def Slow(u,v):                                       # S concave => minimum over [u,v] at an endpoint; S>=0
    if not v < P3: return arb(0)
    return posl(arb(amin(S_(u),S_(v))))

def common(box):
    """returns None if box can be discarded, else enclosure data"""
    (a1,b1),(a2,b2),(a3,b3),(am,bm) = box
    if a1 > b2 or a2 > b3: return None               # order e1<=e2<=e3
    Eu = bm-a1-a2-a3; El = am-b1-b2-b3
    if Eu < 0 or lo(arb(El)) > EMAX: return None
    f = [(P3-b, P3-a) for a,b in ((a1,b1),(a2,b2),(a3,b3))]   # phi_i in [f0,f1]
    if hi(f[2][1]) <= 0: return None
    f = [(arb(amax(arb(0), u)) if not u > 0 else u, v) for u,v in f]
    xl = [arb(lo(x_(u))) for u,v in f]; xu = [arb(hi(x_(v))) for u,v in f]
    # small angles are <= m = min(phi_3, mu);  r = x(m)/m (increasing in m)
    mu_up = arb(bm); mm = f[2][1] if hi(f[2][1]) < bm else mu_up
    r = arb(hi(x_(mm)/mm))
    sig = r*mu_up
    X = arb(hi(xu[0]+xu[1]+xu[2]+sig))
    if X < X0: return None                           # Lemma 8 applies
    if arb(El) > (PI+EMAX)*(1-(S0*X/2).cos()): return None   # contradicts the cap bound (Lemma 7)
    D = sum((Slow(*q) for q in f), arb(0)) + arb(am)*arb(lo(S_(mm)/mm))
    if arb(Eu) < D: return None                      # contradicts the assumption E >= sum S
    return f, xl, xu, r, sig, X, mm, mu_up, El, D

def certify_P(box):
    d = common(box)
    if d is None: return "discard"
    f, xl, xu, r, sig, X, mm, mu, El, D = d
    X = X if X < arb("3.11") else arb("3.11")        # X <= 3 Phi/pi < 3.11
    R = S0*X/2; cR = R.cos(); tan2 = R.tan()**2
    rhs = hi(K*(sig+tan2*X))
    Ll = [cR*u for u,v in f]; Lu = [v/cR for u,v in f]
    yl = [xl[i]*(Lu[i]/2).cos() for i in range(3)]; yu = [xu[i]*(Ll[i]/2).cos() for i in range(3)]
    def term(i, ang):                                # lower bound of (s_i-factor) * cos(angle), angle <= ang <= pi
        c = arb(lo(ang.cos()))
        return yl[i]*c if c > 0 else K*yu[i]*c
    if not PI-Ll[0]-Ll[1]-Ll[2] < PI/2: return "split"   # total planar angle of the small pivots < pi/2
    for Z in range(3):
        somepos = False
        for A in range(3):
            if A == Z: continue
            B = 3-A-Z
            angA = arb(hi((Lu[Z]+Lu[A])/2))
            angB = arb(hi(PI-Ll[A]-(Ll[B]+Ll[Z])/2))
            if not angB < PI: return "split"
            g2 = term(A,angA)+term(B,angB)
            if not (yl[Z]+g2 > rhs): return "split"
            somepos = somepos or (g2 > 0)
        if not somepos: return "split"                   # needed for "minimum at an endpoint"
    return "accept"

def h(c,t): return c*c+2*c*t+4*t*t/3
def certify_I(box):
    d = common(box)
    if d is None: return "discard"
    f, xl, xu, r, sig, X, mm, mu, El, D = d
    F = [v for u,v in f]
    c12 = pos(xu[0]-xl[1]); c13 = pos(xu[0]-xl[2]); c23 = pos(xu[1]-xl[2])
    th = r*mu*(1+mu/2); e = mu*(2*r+xu[1]+r*mu); tau = mu*(2*r+xu[2]+r*mu)
    w12, w13, w23 = F[0]*F[1], F[0]*F[2], F[1]*F[2]
    big = w12*c12*c12+w13*c13*c13+w23*c23*c23+2*e*arb(amax(w12*c12,w13*c13,w23*c23))+w12*e*e
    c3 = pos(2*xu[1]-xl[2])
    g12 = F[0]*h(xu[0],th)+F[1]*h(xu[1],th)+F[2]*h(c3,tau)
    g23 = F[0]*h(xu[0],tau)+F[1]*h(xu[1],th)+F[2]*h(xu[2],th)
    g13 = F[0]*h(xu[0],th)+F[1]*h(xu[1],tau)+F[2]*h(xu[2],th)
    W = big+mu*arb(amax(g12,g23,g13))+2*mu*mu*th*th+4*mu*mu*(xu[0]+th)**2/3
    Ebound = W/(64*PI)
    if Ebound < D: return "accept"
    if arb(El) > Ebound: return "accept"
    return "split"

def run(which, box0):
    cert = {"P":certify_P,"I":certify_I}[which]
    stack=[(box0,0)]; cnt={"discard":0,"accept":0,"split":0}; maxd=0
    while stack:
        box,dep = stack.pop(); maxd=max(maxd,dep)
        s = cert(box); cnt[s]+=1
        if s=="split":
            if dep>70: print("FAILED at",[(float(a),float(b)) for a,b in box]); return False
            k = max(range(4), key=lambda i: float(box[i][1]-box[i][0]))
            a,b = box[k]; c=(a+b)/2
            for q in ((a,c),(c,b)):
                nb=list(box); nb[k]=q; stack.append((nb,dep+1))
    print(which,"VERIFIED",cnt,"max depth",maxd); return True
if __name__=="__main__":
    which=sys.argv[1]
    top=arb(1.0625); m1=arb(3.5); m0=arb(0) if which=="P" else arb(0.1875)
    ok=run(which,[(arb(0),top),(arb(0),top),(arb(0),top),(m0,m1)])
    sys.exit(0 if ok else 1)
