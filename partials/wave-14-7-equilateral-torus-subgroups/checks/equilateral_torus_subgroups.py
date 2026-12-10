from fractions import Fraction as F
from itertools import product
from math import gcd, lcm

def prime_factors(x):
    out=[]
    p=2
    while p*p<=x:
        if x%p==0:
            out.append(p)
            while x%p==0: x//=p
        p+=1
    return out+([x] if x>1 else [])

def verify(dims, permitted, exact_n=None):
    M=lcm(*dims)
    chars=list(product(*(range(d) for d in dims)))[1:]
    primes=prime_factors(M)
    def weight(a):
        m=lcm(*(q//gcd(q,t) for q,t in zip(dims,a)))
        r=F(m*m)
        for p in prime_factors(m): r*=F(p,p-1)
        r/=m # now m^2/phi(m)
        for p in primes:
            pp=[(p**next(k for k in range(1,12) if q%(p**k)!=0)//p,t)
                for q,t in zip(dims,a) if q%p==0]
            s=lcm(*(q//gcd(q,t) for q,t in pp))
            if p==2:
                r*=F(1,2*s) if s>1 else 1
            elif s==1:
                r*=1-F(p**len(pp)-1,p*p-1)
            else:
                r*=F(p,(p+1)*s)
                if all(t%p==0 for q,t in pp):
                    r*=1-F(p**(len(pp)-1),p)
        return r
    w=[weight(a) for a in chars]
    assert all(v>=0 for v in w)==permitted, (dims,w)
    Q=lcm(*(v.denominator for v in w))
    u=[int(Q*v) for v in w]
    def distance(x):
        total=0
        for a,v in zip(chars,u):
            z=sum(ai*xi*(M//q) for ai,xi,q in zip(a,x,dims))%M
            total+=v*min(z,M-z)
        return total
    ds={distance(x) for x in chars}
    assert len(ds)==1 and min(ds)>0, (dims,ds)
    if exact_n is not None:
        assert len({v for v in u if v})==1
        assert sum(v!=0 for v in u)==2*exact_n
        print(f'{len(chars)+1} points in {exact_n} unweighted dimensions')
    return len(chars)

cases=[
    ((3,),True,1), ((9,),True,None), ((3,3,3),True,13),
    ((9,3),True,12), ((9,9),True,36), ((9,3,3),False,None),
    ((2,3,3,3),False,None), ((3,3,3,5,5),False,None),
    ((2,4,8),True,None), ((8,27),True,None), ((2,2,3,3),True,None),
    ((15,15),True,96), ((4,9,15),True,None), ((25,15),True,None),
    ((105,105),True,4608),
]
# The largest product is tested at one difference per order, enough here
# since GL_2(F_p) is transitive on all nonzero local components.
big=cases.pop()
checks=sum(verify(*t) for t in cases)
m=105
S=(3,5,7)
coords=[a for a in product(range(m), repeat=2)
        if all(any(v%p for v in a) for p in S)]
coords=[a for a in coords if a<tuple(-v%m for v in a)]
assert len(coords)==big[2]
def dt(x):
    vals=[sum(ai*xi for ai,xi in zip(a,x))%m for a in coords]
    return sum(min(v,m-v) for v in vals)
assert len({dt((m//d,0)) for d in (3,5,7,15,21,35,105)})==1
print(f'{checks} exhaustive nonzero difference checks; 11025 points in {len(coords)} unweighted dimensions, 7 orbit checks')
