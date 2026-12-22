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
bad=0;n=0
for d in range(5,17):
    m=len(q(d))-1
    for A in (1,3,(d-1)**2,1000):
        for k in range(0,7):
            f=test(d,[A]*k,14); n+=15
            bad+=len([g for g in f if g+k-1>=m])
print("cases",n,"violations",bad)
