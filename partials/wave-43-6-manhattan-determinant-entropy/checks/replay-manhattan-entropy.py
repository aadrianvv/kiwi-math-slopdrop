from random import Random
from math import sqrt,pi,cos,log,exp

def det(M):
    M=[a[:] for a in M]; prev=sign=1
    for k in range(len(M)-1):
        cand=next((i for i in range(k,len(M)) if M[i][k]),None)
        if cand is None:return 0
        if cand!=k:M[k],M[cand]=M[cand],M[k];sign=-sign
        p=M[k][k]
        for i in range(k+1,len(M)):
            for j in range(k+1,len(M)):
                q,r=divmod(p*M[i][j]-M[i][k]*M[k][j],prev)
                assert not r
                M[i][j]=q
        prev=p
    return sign*M[-1][-1]

rng=Random(515045)
cnt=0
for n in range(2,17):
    for i in range(45):
        path=list(range(n))
        if i:rng.shuffle(path)
        v=[path.index(j) for j in range(n)]
        D=[[abs(i-j)+abs(v[i]-v[j]) for j in range(n)] for i in range(n)]
        L=[[0]*n for _ in range(n)]
        for p in (list(range(n)),path):
            for a,b in zip(p,p[1:]):
                L[a][a]+=1;L[b][b]+=1
                L[a][b]-=1;L[b][a]-=1
        tau=det([r[:-1] for r in L[:-1]])
        d=abs(det(D))
        hi=(n-1)*2**(n-1)*tau
        assert 3*hi<=4*d<=4*hi
        if i==0:assert d==hi==(n-1)*4**(n-1)
        cnt+=1
# The smooth factor is the nontrivial part of the mean log.
c=1+sqrt(5)+sqrt(2+2*sqrt(5))
m=2048
summed=exp(sum(log((2*cos(2*pi*j/m)+1)**2+1) for j in range(m))/m)
assert abs(2*summed-c)<1e-10
print(cnt,"exact determinant comparisons, plus smooth-symbol integration")

# Direct finite group walk counts and the square grid count by lattice endpoints.
from collections import defaultdict
for n in range(5,66):
    for k in range(1,n):
        walk={(0,0):1}
        cyclic={0:1}
        for length in range(1,7):
            a=defaultdict(int); b=defaultdict(int)
            for (x,y),z in walk.items():
                for dx,dy in ((1,0),(-1,0),(0,1),(0,-1)):a[x+dx,y+dy]+=z
            for x,z in cyclic.items():
                for t in (1,-1,k,-k):b[(x+t)%n]+=z
            walk,cyclic=a,b
            assert cyclic[0]==sum(z for (x,y),z in walk.items() if (x+y*k)%n==0)
            assert cyclic[0]>=walk.get((0,0),0)
print(6 * sum(n-1 for n in range(5,66)), "exact quotient return-count comparisons")
