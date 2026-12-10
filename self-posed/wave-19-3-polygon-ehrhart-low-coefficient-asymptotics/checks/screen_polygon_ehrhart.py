from fractions import Fraction
from sys import argv

def traces(max_s,max_n):
    assert max_n>=2
    P=[1]+[0]*max_n
    Q=[1,-1]+[0]*(max_n-1)
    out={}
    for s in range(1,max_s+1):
        a=[0]*(max_n+1)
        for j in range(1,max_n+1):
            a[j]=-j*Q[j]-sum(Q[i]*a[j-i] for i in range(1,j))
        out[s]=a
        P,Q=Q,[2*Q[i]-P[i]-(Q[i-1] if i>0 else 0) for i in range(max_n+1)]
    return out

def polynomial(values):
    rows=[Fraction(x) for x in values]; p=[0]*len(rows); bas=[Fraction(1)]
    for j in range(len(p)):
        for i,v in enumerate(bas):
            p[i]+=v*rows[0]
        rows=[y-x for x,y in zip(rows, rows[1:])]
        old=bas
        bas=[((old[i-1] if i else 0)-j*(old[i] if i<len(old) else 0))/(j+1) for i in range(len(old)+1)]
    return p

N=int(argv[1]) if len(argv)>1 else 24
T=traces(2*N+4,N)
for n in range(3,N+1):
    values=[sum((t+2-s)*T[s][n] for s in range(1,t+2)) for t in range(2*n+3)]
    p=polynomial(values)
    assert sum(x*(2*n+3)**i for i,x in enumerate(p))==sum((2*n+5-s)*T[s][n] for s in range(1,2*n+5))
    neg=[(i,x) for i,x in enumerate(p) if x<0]
    print(n,len(neg),'first negative:',neg[:1],'linear:',p[1],flush=True)
