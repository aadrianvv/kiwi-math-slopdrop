"""Small finite checks only. Use m=8 as the core size, not the asymptotic choice.
Requires Python 3, NumPy, SciPy and SymPy. MILP is only used to find an allowed
factor; the output is checked as discrete edges before use. The cofactor is
computed independently by modular elimination and exact CRT.
"""
from itertools import combinations,product
from random import Random
from fractions import Fraction
from collections import Counter
from scipy.optimize import milp, LinearConstraint, Bounds
import numpy as np
from sympy import prevprime

def E(i,j):
    assert i!=j
    return (min(i,j),max(i,j))

def connected(n,F):
    adj=[set() for _ in range(n)]
    for i,j in F: adj[i].add(j);adj[j].add(i)
    reach=set()
    stack=[0]
    while stack:
        v=stack.pop()
        if v not in reach: reach.add(v);stack.extend(adj[v])
    return len(reach)==n

def determinant(A,tau_bound):
    # Leading principal pivots, skip primes dividing any of those pivots.
    p=2**29
    M=1
    y=0
    while M<=tau_bound:
        p=int(prevprime(p))
        L=A%p
        z=1
        for i in range(len(L)):
            a=int(L[i,i])
            if not a: break
            z=z*a%p
            scale=(L[i+1:,i]*pow(a,-1,p))%p
            L[i+1:,i+1:]=(L[i+1:,i+1:]-scale[:,None]*L[i,i+1:])%p
        else:
            y+=M*(((z-y)*pow(M,-1,p))%p)
            M*=p
    assert 0<y<=tau_bound
    return y

def sign(u,x): return (-1)**((u&x).bit_count()%2)

def check(n,h,m=8):
    assert n*h%2==0 and h<=(n-1)//2
    s=(30*n+h-1)//h
    s+=(n-s)%3
    N=(n-s)//3
    k=(N-3)//(3*m)
    M=k*m
    assert k>0 and s>=60
    sets=[{1,2,5},{3,4,6,7}]
    L={u:tuple(sorted(sum(sign(u,x) for x in S) for S in sets)) for u in range(m)}
    core=set()
    forbidden=set()
    def add(i,j,neg=False,twist=False):
        forbidden.add(E(i,j))
        for a,b in product(range(3),repeat=2):
            target=(1,0,2)[a] if twist else a
            if (b==target) != neg:
                e=E(3*i+a,3*j+b)
                assert e not in core
                core.add(e)
    for z in range(k):
        for j,S in enumerate(sets):
            base=M+(2*z+j)*m
            for u,x in product(range(m),repeat=2): add(z*m+u,base+x,neg=sign(u,x)<0)
            for x,y in combinations(range(m),2):
                if x^y in S: add(base+x,base+y)
    a,b,c=3*M,3*M+1,3*M+2
    for i,j in [(M-1,a),(a,b),(b,c)]: add(i,j)
    add(c,M-1,twist=True)
    for i,j in combinations(range(M),2):
        if j//m-i//m<=1: forbidden.add(E(i,j))
    deg=Counter(v for e in core for v in e)
    need=[h-deg[3*i]-(int(i>0)+int(i<M-1) if i<M else 0) for i in range(N)]
    r=next(u for u in (6,8,10) if (h-u)%3==0)
    j=next(i for i in range(3) if (s*(h-r)//3-4*i-sum(need))%3==0)
    Z=s*(h-r)//3-4*j
    z=[x%3 for x in need]
    for i in range((Z-sum(z))//3): z[i%N]+=3
    assert sum(z)==Z and max(z)<=s
    sp=[3*N+i for i in range(s)]
    for i in range(s):
        for step in range(1,r//2+1): core.add(E(sp[i],sp[(i+step)%s]))
    special=[]
    for w in range(j):
        four=[sp[6*(4*w+j0)] for j0 in range(4)]
        special+=four
        for x,y in combinations(four,2):
            assert E(x,y) not in core
            core.add(E(x,y))
    order=[v for v in sp if v not in special]+special
    pos=0
    for i,count in enumerate(z):
        for _ in range(count):
            v=order[pos%s]
            for u in range(3): core.add(E(3*i+u,v))
            pos+=1
    f=[(x-y)//3 for x,y in zip(need,z)]
    choices=[e for e in combinations(range(N),2) if e not in forbidden]
    inc=np.zeros((N,len(choices)))
    for i,(u,v) in enumerate(choices): inc[u,i]=inc[v,i]=1
    out=milp(np.zeros(len(choices)),integrality=1,bounds=Bounds(0,1),constraints=LinearConstraint(inc,f,f))
    assert out.success
    F=[edge for edge,x in zip(choices,out.x) if x>0.5]
    assert connected(N,F) and [sum(i in e for e in F) for i in range(N)]==f
    for u,v in F:
        for i,j in product(range(3),repeat=2):
            e=E(3*u+i,3*v+j)
            assert e not in core
            core.add(e)
    data=[]
    for seed in (0,1):
        rng=Random(seed)
        slots=[]
        for block in range(k):
            perm=list(range(1,m-1));rng.shuffle(perm)
            slots.extend([block*m+i for i in [0]+perm+[m-1]])
        P={E(3*i+j,3*w+j) for i,w in zip(slots,slots[1:]) for j in range(3)}
        assert not P&core
        R=core|P
        assert connected(n,R)
        for mode in (-1,1):
            G=R if mode==-1 else set(combinations(range(n),2))-R
            q=h if mode==-1 else n-h
            d=h if mode==-1 else n-1-h
            assert connected(n,G)
            A=np.zeros((n,n),dtype=np.int64)
            for i,j in G:
                A[i,i]+=1;A[j,j]+=1;A[i,j]-=1;A[j,i]-=1
            assert all(A.diagonal()==d)
            tau=determinant(A[:-1,:-1],d**(n-1))
            x={pair:q-sum(Fraction(m,q+mode*e) for e in pair) for pair in set(L.values())}
            D=1
            for pair in L.values():
                for e in pair: D*=(q+mode*e)**k
            pairword=[L[u%m] for u in slots]
            K,old=1,0
            for pair in pairword: K,old=x[pair]*K-old,K
            d0=q**3-2*q
            beta0=2*(q*q-1)
            fp=D*(d0*K-(beta0+2)*old)
            fm=D*(d0*K-(beta0-2)*old)
            assert fp.denominator==fm.denominator==1 and tau%(int(fp)*int(fm))==0
            y=(fp/D+(beta0+2)*(fm-fp)/(4*D))/d0/((fm-fp)/(4*D))
            # Use a narrow envelope, not just a nearest-digit heuristic.
            lo=min(x.values())-Fraction(1,q-1)
            hi=max(x.values())
            for i in range(M-1,-1,-1):
                if i:
                    candidates=[p for p,v in x.items() if 1/hi<=v-y<=1/lo]
                else:
                    candidates=[p for p,v in x.items() if y==v]
                assert candidates==[pairword[i]],(i,candidates,pairword[i])
                if i: y=1/(x[candidates[0]]-y)
            data.append((mode,tau,tuple(pairword)))
            print(n,h,'blocks:',k,'d:',d,'assignment:',seed,'tree count bits:',tau.bit_length(),flush=True)
    assert len({p for _,_,p in data})==2 and len({t for _,t,_ in data})==4

for n,h in [(240,100),(241,110),(248,105),(264,128),(278,94)]: check(n,h)
print('All direct regular/co-regular graph replays passed.')
