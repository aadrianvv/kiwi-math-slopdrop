from fractions import Fraction as F

def check(d, D, mincut):
    cutoff = (d*D.denominator + D.numerator - 1)//D.numerator
    lo = max(cutoff,mincut)
    parity = lambda z,p: z+((p-z)%2)
    for q0 in range(mincut,cutoff):
        if d%2==0 and q0%2: continue
        def slot(t,q1=None):
            lb=max(lo,t*(d+1-t)-q0)
            if q1 is not None:
                lb=max(lb,(t-1)*(d+2-t)-q1)
            return F(1,parity(lb,q0+d*t))
        assert F(1,q0)+sum(slot(t) for t in range(1,d)) <= D
        for q1 in range(mincut,cutoff):
            if (q1-q0-d)%2 or q0+q1<d: continue
            assert F(1,q0)+F(1,q1)+sum(slot(t,q1) for t in range(2,d+1)) <= D*F(d+1,d)

for d in range(4,40):
    check(d,F(7,5) if d%2==0 else F(3,2),
             2 if d%2==0 or d in (5,7) else 1)
