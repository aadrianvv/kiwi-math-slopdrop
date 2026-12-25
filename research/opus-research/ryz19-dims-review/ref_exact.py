"""Referee's exact checks for Theorem A (python-flint; own recurrence, no use of the author's code).
Z_l from (l+n-2) Z_{l+1} = (2l+n-2) x Z_l - l Z_{l-1}; Z_l = E_l(z) or x O_l(z), z=x^2, reduced modulo m(z)=Z_p/x over F_q, q=2^61-1.
If deg(m mod q)=(p-1)/2 and gcd(m,Z_l)=1 over F_q then m and Z_l have no common root over Q-bar: the check is rigorous.
R3: all roots of m lie in (0,1), so by Kronecker a/pi is rational iff 4z is an algebraic integer; tested on the exact monic polynomial."""
import sys,time
from flint import nmod_poly,nmod,fmpz_poly,fmpq
Q=2**61-1
def coeffs(n,p):
    M=(p-1)//2; c=[fmpq(1)]
    for i in range(M): c.append(c[-1]*fmpq((i-M)*(2*i+2*M+n),(2*i+3)*(i+1)))
    return c
def md(c): return int(c.p)*pow(int(c.q),-1,Q)%Q
def common(n,p,LM):
    m=nmod_poly([md(c) for c in coeffs(n,p)],Q); assert m.degree()==(p-1)//2
    z=nmod_poly([0,1],Q); A=nmod_poly([1],Q)%m; B=nmod_poly([1],Q)%m; bad=[]   # Z_0=1, Z_1=x*1
    for l in range(1,LM):
        t=B if l%2==0 else (z*B)%m           # x*Z_l in the other parity class
        C=(t*nmod(2*l+n-2,Q)-A*nmod(l,Q))*nmod(pow(l+n-2,-1,Q),Q)
        A,B=B,C
        if l+1==p: assert C==0; continue
        if C==0 or m.gcd(C).degree()>0: bad.append(l+1)
    return bad
def integral4z(n,p):
    c=coeffs(n,p); M=len(c)-1
    return all((c[i]*fmpq(4)**(M-i)/c[M]).q==1 for i in range(M))
def irreducible(n,p):
    c=coeffs(n,p); L=1
    from math import lcm
    for a in c: L=lcm(L,int(a.q))
    f=fmpz_poly([int(a.p)*(L//int(a.q)) for a in c]).factor()[1]; return len(f)==1 and f[0][1]==1
def ABC(n,p):
    M=(p-1)//2; r=lambda i:i*(2*i+n)%p
    def Phi(T):
        x=1
        for i in range(M): x=x*(r(i)-T)%p
        return x
    P=Phi(r(M)); A=P!=0
    if not A: return (False,None,None)
    Bc=all((Phi(r(j))-P)%p for j in range(p) if r(j)!=r(M))
    C=sum(pow(r(i)-r(M),-1,p) for i in range(M))%p!=0 and sum(r(i)==r(M) for i in range((p*p-1)//2))>=2
    return A,Bc,C
if __name__=="__main__":
    jobs=[(n,p) for n in range(34,61) for p in range(3,n+1) if all(p%d for d in range(2,p)) and p%2 and n%p==0]
    jobs+=[(15,5),(21,7),(33,11),(105,7),(1001,13),(8,5),(16,11),(32,17),(64,11),(128,13),(256,43),(512,257),(1024,19),(2048,5),(2048,41),(4096,683),(97,97),(211,211)]
    for n,p in jobs:
        t=time.time(); LM=3000 if p<60 else 1500
        assert ABC(n,p)==(True,True,True)
        b=common(n,p,LM); i4=integral4z(n,p); irr=irreducible(n,p) if p<100 else 'skipped'
        assert not b and not i4 and irr
        print(f"n={n} p={p}: ABC ok; no common zero for l<={LM}, l!=p; 4z not integral; irreducible {irr}  [{time.time()-t:.1f}s]",flush=True)
