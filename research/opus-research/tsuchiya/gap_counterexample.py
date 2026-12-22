"""Rigorous (Arb ball) counterexample to the tempting 'gap lemma':
 p real-rooted, symmetric, gaps nondecreasing away from 0  =/=>  same for p'.
 p(x) = x^m (x^2-1/16) prod_{j=0}^{M-1}(x^2-(5/4+j)^2).  Gaps (outward): 0,..,0,1/4,1,1,1,...
 f=p'/p is evaluated exactly through digamma; f is decreasing between roots, so signs of f bracket critical points."""
from flint import arb, fmpq, ctx
ctx.prec = 200
def q(a,b=1): return arb(fmpq(a,b))
def f(x,m,M):
    P=q(5,4)
    s = m/x + 1/(x-q(1,4)) + 1/(x+q(1,4))
    # sum_{j<M} 1/(x-P-j) = -(psi(P+M-x)-psi(P-x));  sum 1/(x+P+j) = psi(x+P+M)-psi(x+P)
    # psi(P-x) by reflection when P-x<0:  psi(1-y)=psi(y)+pi*cot(pi*y)
    y=1-(P-x); psi_neg = y.digamma()+arb.pi()*(arb.pi()*y).cos()/(arb.pi()*y).sin()
    return s-((P+M-x).digamma()-psi_neg)+((x+P+M).digamma()-(x+P).digamma())
def crit(k,m,M):           # critical point in (5/4+k-1, 5/4+k), k>=1
    lo=q(1,4)+k; hi=q(5,4)+k
    a=lo+q(1,10**30); b=hi-q(1,10**30)
    assert f(a,m,M)>0 and f(b,m,M)<0
    for _ in range(110):
        c=((a+b)/2).mid(); v=f(c,m,M)
        if v>0: a=c
        elif v<0: b=c
        else: break
    return a,b
for m,M in ((1000,10**9),(10**5,10**9),(10**6,10**10)):
    # roots 5/4,9/4,13/4 -> critical points just below 5/4 (k=0), 9/4, 13/4
    def crit0():
        a=q(1,4)+q(1,10**30); b=q(5,4)-q(1,10**30)
        assert f(a,m,M)>0 and f(b,m,M)<0
        for _ in range(110):
            c=((a+b)/2).mid(); v=f(c,m,M)
            if v>0: a=c
            elif v<0: b=c
            else: break
        return a,b
    c0,c1,c2=crit0(),crit(1,m,M),crit(2,m,M)
    # upper bound of (c2-c1)-(c1-c0)
    up=c2[1]+c0[1]-2*c1[0]
    print("m=%d M=%d second difference of critical points <= %s ; negative: %s"%(m,M,up.str(8),bool(up<0)))
