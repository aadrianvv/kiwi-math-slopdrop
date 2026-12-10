#!/usr/bin/env python3
from collections import Counter
import random
from sympy import Matrix, Rational as R

def rounding(A,m):
    n=len(A); V=[(i,j,b) for i in range(n) for j in range(n) for b in range(m)]
    w={v:R(1,m) for v in V}
    weights={}
    for i,j,b in V:
        opts=Counter(x for x in (b,(A[i][j]-b)%m) if x)
        weights[i,j,b]={(side,a,c):h for c,h in opts.items()
                        for side,a in ((0,i),(1,j))}
    while True:
        active=[v for v in V if 0<w[v]<1]
        if not active:break
        load=Counter()
        for v in active:load.update(weights[v])
        protected=[a for a,s in load.items() if s>8]
        cells=sorted({v[:2] for v in active})
        M=Matrix([[int(v[:2]==a) for v in active] for a in cells]+
                 [[weights[v].get(a,0) for v in active] for a in protected])
        assert M.rows<M.cols
        direction=M.nullspace()[0]
        t=min(((1-w[v])/d if d>0 else -w[v]/d)
              for v,d in zip(active,direction) if d)
        for v,d in zip(active,direction):w[v]+=t*d
        assert t>0 and all(0<=w[v]<=1 for v in V)
    C=[[[0]*n for _ in range(n)] for _ in range(m)]
    for i in range(n):
        for j in range(n):
            sel=[b for b in range(m) if w[i,j,b]==1]
            assert len(sel)==1
            for c in (sel[0],(A[i][j]-sel[0])%m):
                if c:C[c][i][j]+=1
    for H in C[1:]:
        assert all(abs(sum(l)-R(2*n,m))<=8 for l in [*H,*zip(*H)])
    return C

def complete(C,m,d):
    n=len(C[0]); base=(2*n+m-1)//m+8
    P=[0]+[base]*(m-1)
    P[1]+=8*(m-1)*(m-2)
    P[1]+=(d-sum(r*p for r,p in enumerate(P)))%m
    Rq=[[P[r]-sum(C[r][i]) for r in range(m)] for i in range(n)]
    Cq=[[P[r]-sum(C[r][i][j] for i in range(n)) for r in range(m)] for j in range(n)]
    def quota(x):
        z=x[1]-sum((m-r)*x[r] for r in range(2,m))
        assert z>=0 and z%m==0 and min(x)>=0
        return [0,z//m]+x[2:]
    Rq,Cq=list(map(quota,Rq)),list(map(quota,Cq))
    for r in range(1,m):
        assert sum(x[r] for x in Rq)==sum(x[r] for x in Cq)
        for i in range(n):
            for j in range(n):
                b=min(Rq[i][r],Cq[j][r]); Rq[i][r]-=b; Cq[j][r]-=b
                if r==1:C[1][i][j]+=b*m
                else:
                    C[1][i][j]+=b*(m-r); C[r][i][j]+=b
    return P

def reconstruct(C,P,m):
    n=len(C[0]); A=[[0]*n for _ in range(n)]
    for r in range(1,m):
        assert all(sum(v)==P[r] for v in [*C[r],*zip(*C[r])])
        for _ in range(P[r]):
            match={}
            def aug(i,seen):
                for j,a in enumerate(C[r][i]):
                    if a and j not in seen:
                        seen.add(j)
                        if j not in match or aug(match[j],seen):
                            match[j]=i
                            return True
                return False
            for i in range(n):assert aug(i,set())
            for j,i in match.items():
                C[r][i][j]-=1
                A[i][j]=(A[i][j]+r)%m
    return A
if __name__=='__main__':
    rng=random.Random(938714); tests=0
    for m in range(2,8):
        for n in range(1,5):
            for _ in range(2):
                d=rng.randrange(m); A=[[rng.randrange(m) for _ in range(n)] for _ in range(n)]
                for i in range(n-1):A[i][-1]=(d-sum(A[i][:-1]))%m
                for j in range(n):A[-1][j]=(d-sum(A[i][j] for i in range(n-1)))%m
                assert all(sum(l)%m==d for l in [*A,*zip(*A)])
                C=rounding(A,m); P=complete(C,m,d)
                assert reconstruct(C,P,m)==A
                tests+=1
        print("all exact color-load, block and Hall checks passed at modulus",m,flush=True)
    print(tests,"instances verified by rational arithmetic")
