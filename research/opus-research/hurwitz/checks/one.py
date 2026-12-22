import sys,time
from flint import fmpz_poly
D=int(sys.argv[1]);GM=int(sys.argv[2])
X=fmpz_poly([0,1])
def prim(p):
    c=p.content(); return p if c==0 else fmpz_poly([a//c for a in p.coeffs()])
def interl(P,Q):
    n=P.degree(); P=prim(P);Q=prim(Q)
    while n>=1:
        Rm=prim(Q[n+1]*X*P-P[n]*Q)
        if Rm.degree()!=n-1 or Rm[n-1]<=0: return False
        Q,P,n=P,Rm,n-1
    return True
# integer normalisation: h_g(d)=d*G*2^d ; recursion d^2 G_d=(d-1)(2d-3)xG_{d-1}-(d-2)(d-3)G_{d-2}+d^2(d-1)^2G_{d,g-1}
# h_d = d*2^d G_d: d h_d = 2(2d-3) x h_{d-1} -4 (d-3) h_{d-2} + d (d-1)^2 h_{d,g-1}
H={}
t0=time.time()
for g in range(GM+1): H[1,g]=None
# strip x^2-1: q_d
for g in range(GM+1):
    H[2,g]=fmpz_poly([1])
def dv(p,d): 
    c=[int(a) for a in p.coeffs()]; assert all(a%d==0 for a in c); return fmpz_poly([a//d for a in c])
for d in range(3,D+1):
    for g in range(GM+1):
        p=2*(2*d-3)*X*H[d-1,g]
        if d>3: p-=4*(d-3)*H[d-2,g]
        p=dv(p,d)
        if g: p+=(d-1)**2*H[d,g-1]
        H[d,g]=p
print("built",time.time()-t0,flush=True)
bad=0
step=int(sys.argv[3]) if len(sys.argv)>3 else 1
for d in range(D-1,2,-step):
    b1=[g for g in range(GM+1) if not interl(H[d,g],H[d+1,g])]
    b2=[g for g in range(1,GM+1) if not interl(H[d,g],H[d+1,g-1])]
    print(d,"(i) fails",b1[:5],len(b1),"(ii) fails",b2[:5],len(b2),time.time()-t0,flush=True)
