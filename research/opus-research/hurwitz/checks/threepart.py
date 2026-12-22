"""Exact checks for the (g,n)=(0,3) argument. Usage: python threepart.py D
1. G_{a,b,c} from the cut-and-join recursion equals -h*Im(Z)/2, all a>=b>=c, a+b+c<=D.
2. h*Im(Q_{a+1} conj Q_a) = P_a^2 - P_{a-1}P_{a+1}, a<=40.
3. strict interlacing of the triples, by the exact Euclidean test."""
import sys
from flint import fmpq_poly, fmpq, fmpz_poly
import comp
D=int(sys.argv[1]); comp.D=D; comp.GM=0; comp.t0=__import__("time").time(); comp.main()
X=fmpq_poly([0,1]); X2=X*X-1
P=[fmpq_poly([1]),X]
for j in range(1,45): P.append(((2*j+1)*X*P[j]-j*P[j-1])/(j+1))
Q=lambda m:(P[m-1],P[m-1].derivative()/m)          # a+i h b, h^2=1-x^2
mul=lambda A,B:(A[0]*B[0]+X2*A[1]*B[1],A[0]*B[1]+A[1]*B[0])
E=(X,fmpq_poly([1])); E2=mul(E,E)
def G(a,b,c): return X2*mul(mul(mul(Q(a),Q(b)),Q(c)),E2)[1]/2   # -h*Im = -h^2*b
n=0
for d in range(3,D+1):
    for a in range(1,d-1):
        for b in range(1,min(a,d-a-1)+1):
            c=d-a-b
            if c>b: continue
            assert G(a,b,c)*2**d*(a*b*c)==fmpq_poly(comp.T[0,(a,b,c)]), (a,b,c)
            n+=1
print("formula checked for",n,"triples")
for a in range(1,41):
    A=Q(a+1);B=Q(a); im=A[1]*B[0]-A[0]*B[1]
    assert -X2*im==P[a]*P[a]-P[a-1]*P[a+1]
print("Turan identity checked for a<=40")
def strict(P1,Q1):
    n=P1.degree(); P1=P1/P1[n];Q1=Q1/Q1[n+1]
    while n>=1:
        R=X*P1-Q1
        if R.degree()!=n-1 or R[n-1]<=0: return False
        Q1,P1,n=P1,R/R[n-1],n-1
    return True
m=0
for d in range(3,D):
    for a in range(1,d-1):
        for b in range(1,d-a):
            c=d-a-b
            if c>b: continue
            assert strict(G(a,b,c)/X2,G(a+1,b,c)/X2); m+=1
print("strict interlacing checked for",m,"pairs")
