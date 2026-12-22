import sys
from flint import fmpz_poly,fmpq_poly,fmpq
from disc import nreal
def q(d):
    # p_d(x,nu) as list over nu of fmpq_poly in x
    x=fmpq_poly([0,1])
    A=[fmpq_poly([1])];B=[x]
    if d==2: return A
    for k in range(4,d+1):
        b=fmpq((k-3)*(k-1),(2*k-3)*(2*k-5)); C=[fmpq_poly([])]*(max(len(B),len(A)+1))
        for i,p in enumerate(B): C[i]=C[i]+x*p
        for i,p in enumerate(A):
            C[i]=C[i]-b*p; C[i+1]=C[i+1]+b*(k-2)**2*p
        A,B=B,C
    while B[-1]==0: B=B[:-1]
    return B
def yp(p): # x^par * poly(x^2) -> fmpz_poly in y
    c=p.coeffs(); 
    if not c: return fmpz_poly([])
    par=(len(c)-1)%2; r=fmpq_poly(c[par::2]); return fmpz_poly([int(a) for a in r.numer().coeffs()])
def test(d,al,G):
    F=q(d)+[fmpq_poly([])]*(G+1); F=F[:G+1]
    for a in al:
        for g in range(1,G+1): F[g]=F[g]+a*F[g-1]
    return [g for g in range(G+1) if F[g]!=0 and not nreal(yp(F[g]))]
from flint import fmpz_poly
from math import comb
from disc import nreal
for d in list(range(5,31))+[36,42,50]:
    D=d-1; m=len(q(d))-1
    G=70
    h=[1]+[0]*G
    for j in range(1,D+1):
        for g in range(1,G+1): h[g]+=j*j*h[g-1]
    bad=[g for g in range(1,G+1) if not nreal(fmpz_poly([comb(m,i)*h[g-i] for i in range(min(m,g)+1)]))]
    print(d,"m",m,"bad g",bad[:12],len(bad))
