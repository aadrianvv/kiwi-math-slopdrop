"""Exact arithmetic for the 1/n term of a one-step Cayley packing log ratio."""
from itertools import combinations, product, permutations
from functools import cache
from collections import defaultdict
import sympy as sp
p=sp.symbols('p')
q=1-p
def edge(i,j):return (min(i,j),max(i,j))
def verts(F):return 1+max(max(e) for e in F) if F else 0
@cache
def canon(F):
    if not F:return ()
    d=defaultdict(list)
    for v in set(sum(F,())): d[sum(v in e for e in F)].append(v)
    def relabel(order):
        x=sum(order,())
        return tuple(sorted(edge(x.index(i),x.index(j)) for i,j in F))
    return min(relabel(w) for w in product(*(permutations(d[j]) for j in sorted(d,reverse=True))))
@cache
def falling(v,f):
    x=sp.symbols("x")
    return list(reversed(sp.Poly(sp.prod(1-x*i for i in range(v,v+f)),x).all_coeffs()))
def walk(x,y,length,n):
    if not length:
        if x==y:yield n,1,()
        return
    for z in range(n+1):
        if z==x:continue
        for t,sgn in [(x,1),(z,-1)]:
            for n2,b,F in walk(t,y,length-1,max(n,z+1)):
                yield n2,b*sgn,F+(edge(x,z),)
def detwalk(S,U,length,n):
    if not S:
        if not length: yield n,1,()
        return
    for j,e in enumerate(U):
        for i,x in enumerate(S[0]):
            for k,y in enumerate(e):
                for l in range(length+1):
                    for nn,b,F in walk(x,y,l,n):
                        for mm,a,G in detwalk(S[1:],U[:j]+U[j+1:],length-l,nn):
                            yield mm,(-1)**(j+i+k)*a*b,F+G
def reduce(F):
    if len(set(F))==len(F):
        yield canon(tuple(sorted(F))),1
        return
    e=next(e for e in F if F.count(e)>1)
    G=list(F)
    G.remove(e);G.remove(e)
    for H,c in reduce(G):yield H,c*p*q
    for H,c in reduce(G+[e]):yield H,c*(1-2*p)
@cache
def expansion(F,K,anchor):
    # anchor=True computes qi times the nontrivial terms containing F[0].
    n=verts(F);m=len(F)
    ans=defaultdict(int)
    for r in range(1,m+1):
        for S in combinations(F,r):
            if anchor and F[0] not in S:continue
            for j in range(2*K+2*int(anchor)-m-r+1):
                if anchor and r+j==1:continue
                for nn,b,W in detwalk(S,S,j,n):
                    k=r+j-(nn-n)-int(anchor)
                    if k>K:continue
                    fac=b*q**(-r-j)*(p*q/2 if anchor else 1)
                    for a in range(r+1):
                        for T in combinations(S,a):
                            A=list(W)+list(T)+[e for e in F if e not in S]
                            for G,c in reduce(A):
                                for l,g in enumerate(falling(n,nn-n)):
                                    if len(G)<=2*(K-k-l):
                                        ans[K-k-l,G]+=g*c*fac*(-1)**a*q**(r-a)
    return {key:sp.factor(val) for key,val in ans.items() if val!=0}
@cache
def correction(F,K):
    if not F or 2*K<len(F)+1:return 0
    return sp.factor(sum(c*nu(G,r) for (r,G),c in expansion(F,K,False).items()))
def nu(G,r):
    return mu(G,r)-correction(G,r)

# At leading order 1/n^2 four-edge coefficients count adjacent pairings.
adj=((0,1),(0,2))
star=adj+((0,3),)
path=((0,1),(0,2),(1,3))
tri=adj+((1,2),)
c=p*q**2/(p-2)
d=2*p*(p-1)*(p**3-6*p**2+10*p-6)/(p-2)**3
def touch(e,f):return int(bool(set(e)&set(f)))
def mu(F,K):
    if not F:return int(not K)
    if len(F)==1 or 2*K<len(F):return 0
    if len(F)==2:
        if K==1:return c if F==adj else 0
        if K==2:return d if F==adj else -2*p**2*(p-1)/(p-2)
    if len(F)==3 and K==2:
        if F==star:return 4*p*q**4/(p-2)**2
        if F==path:return 2*p**2*(p-1)**3/(p-2)**2
        if F==tri:return p*(p-1)**3*(p**2+2*p+4)/(p-2)**2
        return 0
    if len(F)==4 and K==2:
        return c**2*sum(touch(F[0],F[i])*touch(*(F[j] for j in range(1,4) if j!=i)) for i in range(1,4))
    raise ValueError((F,K))
def error(F,e,K):
    A=(e,)+tuple(f for f in F if f!=e)
    rhs=p*(correction(F,K)-q*correction(canon(A[1:]),K))
    for (r,G),coef in expansion(A,K,True).items():
        rhs+=coef*nu(G,r)
    return sp.factor(mu(F,K)-rhs)
if __name__=="__main__":
    classes={()}
    for size in range(1,5):
        classes={canon(tuple(sorted(F+(e,)))) for F in classes for e in combinations(range(verts(F)+2),2) if e not in F}
        for K in (1,2):
            if 2*K<size:continue
            for F in classes:
                for e in F:
                    err=error(F,e,K)
                    assert err==0,(K,F,e,err)
            print("Checked",len(classes),"classes, size",size,"order",K,flush=True)
    u=p*q;v=u/(2-p);a=1-2*p
    V1=-u-3*c+d
    M3=a*u+3*a*c+mu(star,2)
    U=M3+3*a*v
    Q=3*v**2+4*u*v+2*u**2
    P=sp.factor(-(V1-u)/(2*q**2)-U/(3*q**3)-Q/(4*q**4)+v**2/(4*q**4))
    print("V1",sp.factor(V1),"M3",sp.factor(M3),"U",sp.factor(U),"Q",sp.factor(Q))
    print("P",P,sp.apart(P,p))
    target=-p*(3*p**4-21*p**3+45*p**2-37*p+8)/(3*(p-2)**3*(p-1)**2)
    assert sp.factor(P-target)==0
    assert sp.factor(2*q**2*(1-2*v/q-2*v.diff(p))-2*v**2)==0
    assert sp.factor(u+c-v)==0
    print("Coefficient identities verified.")
