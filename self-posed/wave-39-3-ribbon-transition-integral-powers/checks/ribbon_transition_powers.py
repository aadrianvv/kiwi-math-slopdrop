from math import comb,factorial
from collections import Counter

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def multiset(m,d):
    t=(m-d)//2
    for j in range(t+1):
        a=2*C(m,t-j) if (m-d)%2 else C(m+1,t-j)
        yield from [factorial(d)*C(j+d,d)]*a

def ordp(x,p,k):
    s=0
    while s<k and x%p==0:
        s+=1;x//=p
    return s
def diag_pp(A,p,k):
    n=len(A);q=p**k
    rec=[]
    for i in range(n):
        best=min(((ordp(A[r][c],p,k),r,c) for r in range(i,n)
                  for c in range(i,n)),default=(k,i,i))
        b,r,c=best
        if b==k:break
        rec.append(b);v=p**b
        A[i],A[r]=A[r],A[i]
        for k0 in range(i,n):A[k0][i],A[k0][c]=A[k0][c],A[k0][i]
        inv=pow(A[i][i]//v,-1,q)
        A[i]=[(a*inv)%q for a in A[i]]
        for r in range(i+1,n):
            x=A[r][i]//v
            if x:
                for c in range(i+1,n):A[r][c]=(A[r][c]-x*A[i][c])%q
            A[r][i]=0
    return Counter(rec)
done=0
for m in range(7):
    n=2**m
    surj=[[0]*(m+1) for _ in range(m+1)];surj[0][0]=1
    for k in range(1,m+1):
        for d in range(1,k+1):
            surj[k][d]=d*(surj[k-1][d]+surj[k-1][d-1])
    for d in range(m+1):
        diag=list(multiset(m,d))
        if d==1:assert len(diag)==n-C(m,m//2)
        for p,k in [(2,1),(2,3),(3,2),(5,2),(7,1)]:
            q=p**k
            M=[[surj[(v^u).bit_count()][d]%q if v&u==u else 0
                for u in range(n)] for v in range(n)]
            expected=Counter(s for x in diag if (s:=ordp(x,p,k))<k)
            assert diag_pp(M,p,k)==expected,(m,d,p,k)
            done+=1
print(done,'independent direct prime-power diagonal checks passed')
