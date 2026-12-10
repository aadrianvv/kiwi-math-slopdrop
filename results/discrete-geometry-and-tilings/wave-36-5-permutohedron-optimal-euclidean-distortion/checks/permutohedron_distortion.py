from itertools import permutations
from math import factorial
from sympy import Matrix, symbols, expand
for n in range(2,10):
    pts=range(1,n+1)
    worst=[]
    count=0
    for p in permutations(pts):
        inv=sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        if not inv:continue
        sq=sum((i-v)**2 for i,v in zip(pts,p))
        gap=3*n*(n-1)*sq-4*(n+1)*inv**2
        assert gap>=0
        if gap==0:worst.append(p)
        count+=1
    assert worst==[tuple(reversed(pts))]
    print(n,count,'nontrivial pairs relative to identity, only reversal is tight')
x,n=symbols('x n')
for j in range(1,21):
    L=expand((x-1)*(n-x+1)*(x**j-(x-1)**j)+x*(n-x)*(x**j-(x+1)**j))
    assert L.coeff(x,j)==j*(j+1) and L.as_poly(x).degree()==j
print('weighted path top-degree identity confirmed through degree 20')
