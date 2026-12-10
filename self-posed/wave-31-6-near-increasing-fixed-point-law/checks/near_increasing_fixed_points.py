from itertools import combinations,permutations
from collections import Counter
from bisect import bisect_right
from fractions import Fraction
from math import comb,factorial
from functools import lru_cache

@lru_cache(None)
def h(x,y):
    # Integral of t^(x-1)*(1-t)^(y-1) for positive integers.
    return Fraction(factorial(x-1)*factorial(y-1),factorial(x+y-1))

def mass(L,N,j):
    if not L:return int(N==j)
    return 2*L*comb(N,j)*sum((-1)**i * comb(L-1,i)*h(j+2+2*i,N-j+1) for i in range(L))

def subsets():
    count=0
    for n in range(1,13):
        for m in range(0,min(n,4)+1):
            # For m=4 keep the independent brute-force count through n=10.
            if m==4 and n>10: continue
            U=set(range(n));A=[set(v) for v in combinations(range(n),m)]
            B=[sorted(U-v) for v in A];H=Counter()
            for a,x in zip(A,B):
                for b,y in zip(A,B):
                    K=len(a&b);d=sum(i==j for i,j in zip(x,y))
                    H[K,d]+=1
            byn=Counter()
            for (k,d),v in H.items():byn[k]+=v
            for k,ct in byn.items():
                L=m-k;N=n-m-L
                assert ct==comb(n,m)*comb(m,k)*comb(n-m,m-k)
                for d in range(N+1):
                    assert H[k,d]==ct*mass(L,N,d),(n,m,k,d,H[k,d],ct*mass(L,N,d))
            count+=len(A)**2
    return count

def RS(p):
    P=[];Q=[]
    for i,x in enumerate(p):
        for R,S in zip(P,Q):
            j=bisect_right(R,x)
            if j==len(R):
                R.append(x);S.append(i);break
            R[j],x=x,R[j]
        else:
            P.append([x]);Q.append([i])
    return P,Q

def tableau_test():
    count=0; shapes=Counter()
    for n in range(1,9):
        for p in permutations(range(n)):
            P,Q=RS(p);m=n-len(P[0])
            d=sum(i==j for i,j in zip(P[0],Q[0]));f=sum(i==j for i,j in enumerate(p))
            assert abs(f-d)<=2*m,(p,P,Q,d,f)
            shapes[tuple(map(len,P))]+=1
            count+=1
    for lam,c in shapes.items():
        n=sum(lam);m=n-lam[0];mu=lam[1:]
        def f(la):
            out=factorial(sum(la))
            hooks=1
            for i,s in enumerate(la):
                for j in range(s):
                    hooks*=s-j+sum(t>j for t in la[i+1:])
            assert out%hooks==0
            return out//hooks
        fcoll=Fraction(1)
        for j in range(mu[0] if mu else 0):
            fcoll*=Fraction(n-m-j,n-m-j+sum(t>j for t in mu))
        assert Fraction(f(lam),comb(n,m)*f(mu))==fcoll and f(lam)**2==c
    return count,len(shapes)

if __name__=='__main__':
    print(subsets(),'subset pairs across exact conditional mass functions')
    print(tableau_test(),'permutations and shapes for independent RSK and hook checks')
