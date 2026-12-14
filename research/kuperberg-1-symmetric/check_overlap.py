"""Exact checks of the two scalar inequalities used in the overlap lemma.

Each rectangle is closed. All bounds use rational endpoint arithmetic.
Running with python3 (standard library only) raises if any box fails.
"""
from fractions import Fraction as Q


def bounds(t0,t1,w0,w1,endpoint):
    # 0 <= t0 <= t <= t1 <= 1, likewise for w.
    # For the separate endpoint inequality take w0=w1=1.
    rhs=t1*(1-w0)+1-t0**2+Q(11,12)*t1**3
    P=1+t0**2*(1-w1**2)/2
    if endpoint:
        return max(t0**2,4/(3*(1+t1**2))) > rhs**2
    p=1-t1**2*w1**2/(2+t1**2)
    E=p/6+p**2/12+p**3/20+p**4/(30*(1-5*p/7))
    return P**2*max(t0**2,4*E) > rhs**2


def check(t0,t1,w0,w1,endpoint,level=0):
    if bounds(t0,t1,w0,w1,endpoint):
        return 1,level
    if level == 14:
        raise ArithmeticError((t0,t1,w0,w1))
    tm=(t0+t1)/2
    wm=(w0+w1)/2
    parts=[check(a,b,c,d,endpoint,level+1)
           for a,b in [(t0,tm),(tm,t1)]
           for c,d in ([(w0,w1)] if endpoint else [(w0,wm),(wm,w1)])]
    return sum(x[0] for x in parts),max(x[1] for x in parts)


if __name__=="__main__":
    for endpoint in (True,False):
        print("endpoint" if endpoint else "square",
              check(Q(0),Q(1),Q(int(endpoint)),Q(1),endpoint))
