"""Replay for exact cross-intersection at lengths 3 to 12."""
from math import comb

def maxprod(n,ell=3,lo=3,hi=None):
    if hi is None:hi=n
    xs=[x for x in range(1<<n) if lo<=x.bit_count()<=hi]
    N=len(xs)
    mask=(1<<N)-1
    adj=[sum(1<<j for j,y in enumerate(xs) if (x&y).bit_count()==ell) for x in xs]
    def common(B):
        C=mask
        while B:
            b=B&-B
            C&=adj[b.bit_length()-1]
            B-=b
            if not C:break
        return C
    calls=0
    best=0
    witness=None
    def visit(A,B,i):
        nonlocal calls,best,witness
        calls+=1
        score=A.bit_count()*B.bit_count()
        if score>best:best=score;witness=(A,B)
        for j in range(i,N):
            if (A>>j)&1:continue
            BB=B&adj[j]
            if not BB:continue
            AA=common(BB)
            if (AA^A)&((1<<j)-1):continue
            visit(AA,BB,j+1)
    visit(common(mask),mask,0)
    return best,calls, [tuple(xs[i] for i in range(N) if s>>i&1) for s in witness]

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def check_three(t):
    cases=0
    for n in range(t,4*t-3):
        for a in range(n+1):
            for b in range(max(a,1),n-a+1):
                for c in range(b,n-a-b+1):
                    o=n-a-b-c
                    value=3*sum(C(o,t-2*k)*C(a,k)*C(b,k)*C(c,k)
                                for k in range(min(a,t//2)+1))
                    assert value*(1<<(2*t)) <= comb(2*t,t)*(1<<n), (t,n,a,b,c,o)
                    cases+=1
    return cases

if __name__=='__main__':
    total=0
    for t in range(3,13):
        cases=check_three(t);total+=cases
        print(t,'three-set configurations',cases)
    print(total,'three-set configurations exact')
    bounds={(t,n):comb(n,t) for t,cap in ((9,11),(10,11),(11,13),(12,14))
            for n in range(t,cap+1)}
    for (t,n),target in bounds.items():
        score,visits,_=maxprod(n,t,t,n)
        assert score==target, (t,n,score,target)
        assert score*(1<<(2*t)) <= comb(2*t,t)*(1<<n)
        print('finite ground set',t,n,'max product',score,'closures visited',visits)
