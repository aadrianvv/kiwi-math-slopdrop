"""Defant pair counts by independent two-dimensional prefix recurrence."""
from math import comb
from fractions import Fraction

def pairs(s):
    # At rank k, P[j][i] counts pairs of increasing lists ending at j,i.
    total=1;N=2*s+1;prev=None
    for k in range(1,s):
        Q=[[0]*N for _ in range(s+1)]
        if k==1:
            for j in range(1,s+1):
                for i in range(j+1,s+j): Q[j][i]=1
        else:
            acc=[0]*N
            for j in range(1,s+1):
                cum=0
                A=prev[j-1]
                for i in range(1,N):
                    cum+=A[i-1]
                    acc[i]+=cum
                    if j+k<=i<=s+j-1: Q[j][i]=acc[i]
        total+=sum(map(sum,Q))
        prev=Q
    return total

def adjustments():
    a,b=Fraction(2,3),Fraction(1,3)
    p,q=1-a,1-b; C=p*q/(1-a*b)
    lo,hi=Fraction(5,6),Fraction(1,2)
    M=lambda t:p*q/((1-a*t)*(1-b/t))
    assert M(lo)==lo and M(hi)==1
    surv=1-(lo-b)/(1-b)
    rev=C*(a/(1-a)-a*(hi-b)/((1-b)*(1-a*hi)))
    assert (surv,rev,surv*rev)==(Fraction(1,4),Fraction(1,2),Fraction(1,8))
    return surv,rev

if __name__=='__main__':
    expected=[1,3,13,67,378,2244,13737,85767,542685,3466515,22298796,144210388,936575968]
    for s,w in enumerate(expected,1):assert pairs(s)==w
    print('All 13 initial published values reproduced; endpoint constants',adjustments(),flush=True)
    for s in (16,32,64,100,150):
        print('s=',s,'exact count divided by binom(3s,s):',float(Fraction(pairs(s),comb(3*s,s))),flush=True)
