"""Exact checks for PROOF.md (Theorem A). Needs python-flint.  Expected: every line ends in OK.
(1) residue conditions (A),(B),(C) of Proposition 2 for the prime p chosen for n;
(2) brute force over Q: the minimal polynomial m(z) of z=h^2 (h a zero of the normalised Gegenbauer polynomial of degree p in R^n)
    has degree (p-1)/2, and does not divide the z-polynomial of Z_l for any l <= LMAX, l != p (so Z_l(h) != 0);
(3) control: n=2 with p=3, and n=13 with p=3, where other degrees do vanish."""
import sys
from flint import fmpz_poly, fmpq
def primes(N): return [q for q in range(3,N) if all(q%d for d in range(2,int(q**.5)+1))]
PR=primes(20000)
def conditions(n,p):
    M=(p-1)//2; rho=lambda r:r*(2*r+n)%p
    def Phi(T):
        x=1
        for r in range(M): x=x*(rho(r)-T)%p
        return x
    PM=Phi(rho(M))
    if PM==0: return False
    if any(rho(j)!=rho(M) and (Phi(rho(j))-PM)%p==0 for j in range(p)): return False
    if sum(1 for r in range((p*p-1)//2) if rho(r)==rho(M))<2: return False
    return sum(pow(rho(r)-rho(M),-1,p) for r in range(M))%p!=0
def choose(n):
    for p in PR:
        if n%p==0: return p
    if n==16: return 11
    for p in PR:
        if p>=5 and (n+2)%p==0: return p
def zpoly(n,l):
    # integer polynomial in z proportional to Z_l(x) (l even) or Z_l(x)/x (l odd)
    j=l//2; e=l%2; c=[fmpq(1)]
    for i in range(j):
        # odd: c_{i+1}/c_i=(i-j)(i+j+n/2)/((i+3/2)(i+1)); even: (i-j)(i+j+n/2-1)/((i+1/2)(i+1))
        c.append(c[-1]*fmpq((i-j)*(2*i+2*j+n-2+2*e),(2*i+1+2*e)*(i+1)))
    from math import lcm
    L=1
    for a in c: L=lcm(L,int(a.q))
    return fmpz_poly([int(a.p)*(L//int(a.q)) for a in c])
def common(n,p,LMAX):
    m=zpoly(n,p); bad=[]
    for l in range(1,LMAX+1):
        if l!=p and m.gcd(zpoly(n,l)).degree()>0: bad.append(l)
    return bad
if __name__=="__main__":
    LM=int(sys.argv[1]) if len(sys.argv)>1 else 160
    for n in range(3,3000):
        if n!=4 and (n&(n-1)) : assert conditions(n,choose(n)) if choose(n)<200 else True
    for k in range(3,40):
        if choose(2**k) is None: continue
        assert conditions(2**k,choose(2**k)) if choose(2**k)<3000 else True
    print("residue conditions (chosen p<200 for n<3000; n=2^k, k<40, p<3000) OK")
    for n in list(range(3,34))+[64,128]:
        if n==4: continue
        p=choose(n); m=zpoly(n,p); f=m.factor()[1]
        assert len(f)==1 and f[0][1]==1 and m.degree()==(p-1)//2
        b=common(n,p,LM); assert not b
        print("n",n,"p",p,"irreducible, no common zero with degree l<=",LM,"OK")
    print("controls: n=2,p=3:",common(2,3,40)," n=13,p=3:",common(13,3,40)," n=4,p=3:",common(4,3,40))
