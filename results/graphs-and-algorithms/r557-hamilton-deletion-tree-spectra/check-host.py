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


def direct_mod(A,p):
    L=A%p
    z=1
    for i in range(len(L)):
        a=int(L[i,i])
        assert a
        z=z*a%p
        scale=(L[i+1:,i]*pow(a,-1,p))%p
        L[i+1:,i+1:]=(L[i+1:,i+1:]-scale[:,None]*L[i,i+1:])%p
    return z

def block_det(A,N,d):
    # Integral restrictions computed from the actual cofactor, not the digit formula.
    n=len(A)+1
    z=1
    for vec in ((1,-1,0),(1,1,-2),None):
        B=np.zeros((n-1,N if vec else n-1-2*N),dtype=np.int64)
        for i in range(N):
            B[3*i:3*i+3,i]=vec if vec else (1,1,1)
        rows=list(range(0,3*N,3))
        if not vec:
            B[3*N:,N:]=np.eye(n-1-3*N,dtype=np.int64)
            rows+=list(range(3*N,n-1))
        # each basis vector has its first coordinate equal to 1
        C=A@B
        mat=C[rows,:]
        assert np.array_equal(B@mat,C)
        z*=determinant(mat,(2*d)**len(rows))
    assert 0<z<=d**(n-1)
    for p in (268435399,536870909):
        assert direct_mod(A,p)==z%p
    return z

def check(n,h,mode,cycles,m=8):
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
    if mode==-1:
        for i,j in combinations(range(M),2):
            if j//m==i//m or j==i+1:
                for a,b in product(range(3),repeat=2): core.add(E(3*i+a,3*j+b))
    deg=Counter(v for e in core for v in e)
    need=[h-deg[3*i]-mode*(int(i>0)+int(i<M-1) if i<M else 0) for i in range(N)]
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
    for i in list(range(M,N))+list(range(M)):
        count=z[i]
        for _ in range(count):
            v=order[pos%s]
            for u in range(3): core.add(E(3*i+u,v))
            pos+=1
    f=[(x-y)//3 for x,y in zip(need,z)]
    # Obtain a distinct triple in W for each spare endpoint by a bipartite matching.
    from scipy.optimize import linear_sum_assignment
    defect=2 if cycles else 1
    W=list(range(M,N))
    costs=np.array([[int((E(v,3*i) in core)!=(mode==1)) for i in W] for v in sp for _ in range(defect)])
    rr,cc=linear_sum_assignment(costs)
    assert len(rr)==defect*s and not costs[rr,cc].any(),(s,len(W),costs[rr,cc].sum())
    vertices=[3*W[i] for i in cc]
    available=set(range(3*M,3*N))-set(vertices)
    Q=set()
    def allowed(x,y):
        return x//3!=y//3 and E(x//3,y//3) not in forbidden
    if cycles:
        units=[]
        for i,v in enumerate(sp):
            u,w=vertices[2*i:2*i+2]
            units.append((u,v,w))
        for i in range(2):
            U,V=(i+1)%3,3*(M-1)+i
            w=next(w for w in available if allowed(V,w) and allowed(w,U))
            available.remove(w)
            Q.update([E(V,w),E(w,U)])
        units.extend((v,) for v in sorted(available))
        def compat(x,y):
            return all(allowed(a,b) for a in (x[0],x[-1]) for b in (y[0],y[-1]))
        tour=[(3*M-1,)]
        end=(0,)
        while len(tour)<len(units):
            for j,u in enumerate(units):
                if compat(tour[-1],u):
                    tour.append(units.pop(j));break
            else: raise ValueError('short extension')
        j=next(j for j,u in enumerate(units) if compat(tour[-1],u) and compat(u,end))
        tour.extend([units.pop(j),end])
        for u in units:
            j=next(j for j in range(len(tour)-1) if compat(tour[j],u) and compat(u,tour[j+1]))
            tour.insert(j+1,u)
        arr=[x for u in tour for x in u]
        Q.update(E(x,y) for x,y in zip(arr,arr[1:]))
    else:
        Q={E(v,u) for v,u in zip(sp,vertices)}
        avail=sorted(available|set(range(3))|set(range(3*M-3,3*M)))
        assert len(avail)%2==0
        # Mix membership between the two parts to avoid accidental alignment.
        Random(5).shuffle(avail)
        half=len(avail)//2
        cost=np.array([[int(not allowed(x,y)) for y in avail[half:]] for x in avail[:half]])
        rr,cc=linear_sum_assignment(cost)
        assert not cost[rr,cc].any()
        Q.update(E(avail[i],avail[half+j]) for i,j in zip(rr,cc))
    prescribed={E(x//3,y//3) for x,y in Q if y<3*N}
    assert not prescribed&forbidden
    forbidden|=prescribed
    if mode==1:
        for u,v in prescribed:
            f[u]-=1; f[v]-=1
            for i,j in product(range(3),repeat=2): core.add(E(3*u+i,3*v+j))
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
    data=[];fixed=None
    for seed in (0,1):
        rng=Random(seed)
        slots=[]
        for block in range(k):
            perm=list(range(m))
            if seed: perm[2:6]=[4,5,2,3]
            slots.extend([block*m+i for i in perm])
        P={E(3*i+j,3*w+j) for i,w in zip(slots,slots[1:]) for j in range(3)}
        assert (P<=core if mode==-1 else not P&core)
        R=core-P if mode==-1 else core|P
        assert connected(n,R)
        if True:
            G=R if mode==-1 else set(combinations(range(n),2))-R
            q=h if mode==-1 else n-h
            d=h if mode==-1 else n-1-h
            var=P if cycles else {E(3*slots[i]+j,3*slots[i+1]+j) for i in range(1,M-1,2) for j in range(3)}
            J=var|Q
            assert not J&G
            assert set(Counter(v for e in J for v in e))==set(range(n))
            assert all(a==defect for a in Counter(v for e in J for v in e).values())
            if cycles: assert connected(n,J)
            H=G|J
            assert all(a==d+defect for a in Counter(v for e in H for v in e).values())
            assert H-J==G and connected(n,G)
            if fixed is None: fixed=H
            else: assert fixed==H
            A=np.zeros((n,n),dtype=np.int64)
            for i,j in G:
                A[i,i]+=1;A[j,j]+=1;A[i,j]-=1;A[j,i]-=1
            assert all(A.diagonal()==d)
            tau=block_det(A[:-1,:-1],N,d)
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
            print(n,h,'HC' if cycles else 'PM','blocks:',k,'d:',d,'assignment:',seed,'tree count bits:',tau.bit_length(),flush=True)
    assert len({p for _,_,p in data})==2 and len({t for _,t,_ in data})==2

for n,h in [(650,320),(651,320)]:
    for mode in (-1,1):
        check(n,h,mode,True)
        if n%2==0: check(n,h,mode,False)
print('All regular-host replays passed.')
