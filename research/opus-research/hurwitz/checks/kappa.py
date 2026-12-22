import sys
from flint import fmpz_poly
from disc import nreal
from comp import parts,srt,subs
import pickle
T=pickle.load(open("T_14_6.pkl","rb"))
D=int(sys.argv[1]) if len(sys.argv)>1 else 9
GM=6
t=fmpz_poly([0,1])
# connected in t: H*2^d in x -> t: (x-1)^j(x+1)^(d-j)/2^d ; h(t)=(1-t)^d G(x), G*2^d = T
C={}
for (g,mu),v in T.items():
    d=sum(mu)
    if d>D: continue
    if d==1: C[mu,0]=fmpz_poly([1]) if g==0 else C.get((mu,0)); continue
    h=sum((c*(1+t)**i*(1-t)**(d-i) for i,c in enumerate(v)),fmpz_poly([]))
    r=d+len(mu)-2+2*g; q=h/2**d if False else fmpz_poly([int(a)//2**d for a in h.coeffs()]); C[mu,r]=q
from functools import lru_cache
RM=2*GM
@lru_cache(None)
def W(mu,r,k):
    if not mu: return fmpz_poly([1]) if r==0 else fmpz_poly([])
    a,S=mu[0],mu[1:]
    s=fmpz_poly([])
    for I,J,m in subs(S):
        I=(a,)+I
        for r1 in range(r+1):
            c=C.get((srt(I),r1))
            if c is None: continue
            s+=k*m*c*W(J,r-r1,k)
    return s
KS=[(1,1),(1,2),(1,5),(2,1),(5,1),(40,1),(-1,1),(-1,3),(-1,20)]
def Wk(mu,r,p,q): # kappa=p/q: scale: multiply by q^n
    return W2(mu,r,p,q)
@lru_cache(None)
def W2(mu,r,p,q):
    if not mu: return fmpz_poly([1]) if r==0 else fmpz_poly([])
    a,S=mu[0],mu[1:]; s=fmpz_poly([])
    for I,J,m in subs(S):
        n=len(I);I=(a,)+I
        for r1 in range(r+1):
            c=C.get((srt(I),r1))
            if c is None: continue
            s+=p*q**n*m*c*W2(J,r-r1,p,q)
    return s
from disc import ALL
for (p,q) in KS:
    o=[]
    for d in range(2,D+1):
        b=n=0;ex=None
        for mu in parts(d):
            for r in range(1,min(RM,d+2*GM-1)+1):
                P=W2(mu,r,p,q)
                if P==0: continue
                n+=1
                if not nreal(P): b+=1; ex=ex or (mu,r,str(P))
        o.append((d,n,b,ex) if ex else (d,n,b))
    print(p,"/",q,o)
