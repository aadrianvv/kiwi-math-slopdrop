from pathlib import Path
from fractions import Fraction
from math import comb

path=Path(__file__).resolve().with_name('west-n-minus-4-sign-certificate.txt')
# Use explicit coefficient formula rather than the generator's insertion recurrence.
def euler(n):
    return [sum((-1)**j*comb(n+1,j)*(i+1-j)**n for j in range(i+1))
            for i in range(n)]
A={j:euler(j) for j in range(2,130)}
rows=[s.split() for s in path.read_text().splitlines()]
assert [int(a[0]) for a in rows]==list(range(6,130))
points=0
for N,M,*P in rows:
    n=int(N)
    m=int(M)
    assert m==len(P)==(n-1)//2
    W=[6*x for x in A[n]]
    for d, j, c in [
        (1,n-2,26),(1,n-3,15*n-30),(2,n-3,15*n-30),
        (1,n-4,3*n*n-12*n+10),(2,n-4,12*n*n-48*n+28),
        (3,n-4,3*n*n-12*n+10)
    ]:
        for i,v in enumerate(A[j]):W[i+d]-=c*v
    assert W==W[::-1] and W[0]==6 and len(W)==n
    if n%2==0:
        assert not sum(c*(-1)**i for i,c in enumerate(W))
    prev=Fraction(0)
    for i,p in enumerate(P,1):
        a,b=map(int,p.split('/2^'))
        r=Fraction(-a,1<<b)
        assert -1<r<prev
        prev=r
        value=sum(w*(-a)**j*(1 << (b*(n-1-j))) for j,w in enumerate(W))
        assert (-1)**i*value>0,(n,i,p)
        points+=1
print(f'All 124 finite bridge indices 6–129 verified with {points} exact sign points.')
for m in range(128,300):
    from fractions import Fraction as f
    assert f(1,4)-f(1,4*(m-1))-f(4,3*m*(m-1))>f(49,200)
    assert f(5,2)+f(m,m-1)<f(18,5)
# At S=127 square both positive quantities to check the required inequality;
# monotonicity of the quadratic in sqrt(S) handles larger S.
assert f(49,200)*127-f(7,3)>0
assert (f(49,200)*127-f(7,3))**2>f(25,4)*127
