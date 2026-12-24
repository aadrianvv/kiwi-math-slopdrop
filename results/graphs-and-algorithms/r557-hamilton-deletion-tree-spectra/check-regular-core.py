"""Finite replay of Sections 1–4 of the combined regular addendum, not Section 5.
One panel, k=9 and m=8 chosen explicitly to stress simultaneous modes.
Construct the simple regular graph in compressed layer form; check an exact
allowed f-factor, the common Walsh and color actions, rational digit decoding
and the product of all eight integer factors against a direct contrast-block
determinant computation over two primes. This is not a full tree-count replay.
Requires Python 3 and numpy only.
"""
from itertools import combinations,product
from random import Random
from fractions import Fraction
from collections import Counter
import numpy as np

def E(x,y):
    assert x!=y
    return (min(x,y),max(x,y))

def moddet(A,p):
    A=A%p
    z=1
    for i in range(len(A)):
        pivot=int(A[i,i])
        assert pivot
        z=z*pivot%p
        scale=(A[i+1:,i]*pow(pivot,-1,p))%p
        A[i+1:,i+1:]=(A[i+1:,i+1:]-scale[:,None]*A[i,i+1:])%p
    return z

def complete(N,f,banned):
    # Construct and subsequently verify a witness, not a general algorithm.
    nbr=[set() for _ in range(N)]
    def add(i,j):
        assert i!=j and E(i,j) not in banned and j not in nbr[i]
        nbr[i].add(j);nbr[j].add(i)
    res=f[:]
    for step in range(N):
        i=max(range(N),key=res.__getitem__)
        if res[i]==0:break
        opts=[j for j in range(N) if j!=i and res[j] and E(i,j) not in banned and j not in nbr[i]]
        opts.sort(key=res.__getitem__,reverse=True)
        for j in opts[:res[i]]:
            add(i,j);res[i]-=1;res[j]-=1
        if res[i]:break
    todo=[i for i in range(N) for _ in range(res[i])]
    assert len(todo)%2==0
    rng=Random(4)
    while todo:
        i=todo.pop();j=todo.pop()
        if i!=j and E(i,j) not in banned and i not in nbr[j]:
            add(i,j);continue
        for trial in range(20000):
            u=rng.randrange(N)
            if u in (i,j) or u in nbr[i] or E(i,u) in banned:continue
            opt=[v for v in nbr[u] if v not in (i,j) and v not in nbr[j] and E(v,j) not in banned]
            if not opt:continue
            v=rng.choice(opt)
            nbr[u].remove(v);nbr[v].remove(u);add(i,u);add(j,v);break
        else:raise RuntimeError((i,j))
    seen=set()
    st=[0]
    while st:
        i=st.pop()
        if i not in seen: seen.add(i);st.extend(nbr[i])
    assert len(seen)==N and list(map(len,nbr))==f
    pairs={E(i,j) for i in range(N) for j in nbr[i]}
    assert len(pairs)*2==sum(f) and not pairs&banned
    return pairs

k=9;g=4;s=3;m=8;M=2*k*m
X=list(product(range(3),repeat=2))
forms=[v for v in X[1:] if next(x for x in v if x)==1]
colors=[np.array([sum(i*j for i,j in zip(v,x))%3 for x in X]) for v in forms]
basis=[np.array(z)[c] for c in colors for z in ((1,1,-2),(1,-1,0))]
J=np.ones((k,k),dtype=np.int64)
I=np.eye(k,dtype=np.int64)
blocks={'I':I,'neg':J-I,'full':J,'empty':0*I}
for j,c in enumerate(colors):
    W=np.array([1,0,2])[c]
    blocks['normal',j]=(c[:,None]==c[None,:]).astype(np.int64)
    blocks['twist',j]=(W[:,None]==c[None,:]).astype(np.int64)
    blocks['removed',j]=J-blocks['normal',j]
scalar={}
size={}
for key,B in blocks.items():
    assert np.array_equal(B,B.T) and set(np.unique(B))<={0,1}
    assert len(set(B.sum(0)))==1
    size[key]=int(B[0].sum())
    for t,z in enumerate(basis):
        r=B@z;v=int(r[0])
        assert np.array_equal(r,v*z)
        scalar[key,t]=v
def sign(u,x): return (-1)**((u&x).bit_count()%2)
sets=[{1,2,5},{3,4,6,7}]
alphabet={u:tuple(sorted(sum(sign(u,x) for x in S) for S in sets)) for u in range(m)}
def check(n,h,eta):
    d=h if eta==-1 else n-1-h
    q=h if eta==-1 else n-h
    assert n*d%2==0
    S=(30*k*n+h-1)//h
    S+=(n-S)%k
    N=(n-S)//k
    assert (N-3*g)//(6*k*m)==1
    U=0
    V=[(k+2*j+1)*m for j in range(g)]
    markers=[list(range(3*M+3*j,3*M+3*j+3)) for j in range(g)]
    fixed={}
    def use(i,j,key):
        assert E(i,j) not in fixed
        fixed[E(i,j)]=key
    for c in range(2*k):
        for j,A in enumerate(sets):
            base=M+(2*c+j)*m
            for u,x in product(range(m),repeat=2): use(c*m+u,base+x,'I' if sign(u,x)==1 else 'neg')
            for u,v in combinations(range(m),2):
                if u^v in A:use(base+u,base+v,'I')
    for j in range(g):
        cycle=[V[j]]+markers[j]+[V[j]]
        for l,(u,v) in enumerate(zip(cycle,cycle[1:])):use(u,v,('twist' if l==3 else 'normal',j))
    for u,v in combinations(range(M),2):
        closing=(u==U and v in V)
        use(u,v,'full' if closing==(eta==1) else 'empty')
    forbidden=set(fixed)
    allwords=[]
    for seed in (5,16):
        rng=Random(seed)
        ops=fixed.copy()
        orders=[]
        used=set()
        for j in range(g):
            classes=[x for i in range(k) for x in [(-i)%k,k+(2*j-i)%k]]*m
            order=[None]*M
            for c in range(2*k):
                loc=[i for i,x in enumerate(classes) if x==c]
                items=list(range(c*m,(c+1)*m))
                if 0 in loc:order[0]=items.pop(0);loc.remove(0)
                if M-1 in loc:order[-1]=items.pop(0);loc.remove(M-1)
                rng.shuffle(items)
                for i,u in zip(loc,items):order[i]=u
            assert order[0]==U and order[-1]==V[j] and sorted(order)==list(range(M))
            orders.append(order)
            for u,v in zip(order,order[1:]):
                e=E(u,v)
                assert e not in used and ops[e]==('full' if eta==-1 else 'empty')
                used.add(e)
                ops[e]=('removed' if eta==-1 else 'normal',j)
        e=[0]*N
        for (u,v),key in ops.items(): e[u]+=size[key];e[v]+=size[key]
        if seed==5:
            fixed_degree=e.copy()
            r=next(x for x in range(2*k,4*k,2) if (x-h)%k==0)
            v=next(x for x in range(2*k,4*k,2) if (S*((h-r)//k)-x-sum(h-a for a in e))%k==0)
            Z=S*((h-r)//k)-v
            sp={E(i,(i+j)%S) for i in range(S) for j in range(1,r//2+1)}
            for i in range(v//2):
                for j in range(k):
                    pair=E(i,5*k+(i+j)%(v//2))
                    assert pair not in sp;sp.add(pair)
            sd=Counter(x for pair in sp for x in pair)
            index=sorted(range(S),key=sd.__getitem__)
            z=[(h-y)%k for y in e]
            for i in range((Z-sum(z))//k): z[i%N]+=k
            assert max(z)<S and sum(z)==Z
            pos=0
            for i in list(range(M,N))+list(range(M)):
                for _ in range(z[i]):
                    sd[index[pos%S]]+=k;pos+=1
            assert set(sd.values())=={h}
            f=[(h-y-z[i])//k for i,y in enumerate(e)]
            assert min(f)>0
            joins=complete(N,f,forbidden)
        assert e==fixed_degree
        for u,v in joins:e[u]+=k;e[v]+=k
        assert all(e[i]+z[i]==h for i in range(N))
        digits={pair:q-sum(Fraction(m,q+eta*a) for a in pair) for pair in set(alphabet.values())}
        D=1
        for pair in alphabet.values():
            for a in pair:D*=(q+eta*a)**(M//m)
        factors=[]
        decoded=[]
        for j,order in enumerate(orders):
            word=[alphabet[u%m] for u in order]
            K,old=1,0
            for pair in word:K,old=digits[pair]*K-s*s*old,K
            d0=q**3-2*q*s*s
            beta=2*s*s*q*q
            fp=D*(d0*K-beta*old)
            fm=D*(d0*K-(beta-4*s**4)*old)
            assert fp.denominator==fm.denominator==1 and 0<fp<fm
            old=(fm-fp)/(4*s**4*D)
            y=(fp/D+beta*old)/d0/old
            for l in range(M-1,-1,-1):
                if l:
                    low=min(digits.values())-(s*s*Fraction(1,q-1) if l>1 else 0)
                    high=max(digits.values())-(s*s*Fraction(1,q) if l>1 else 0)
                    opts=[pair for pair,x in digits.items() if s*s/high<=x-y<=s*s/low]
                else:opts=[pair for pair,x in digits.items() if x==y]
                assert opts==[word[l]],(opts,word[l],l,digits)
                if l:y=s*s/(digits[opts[0]]-y)
            decoded.append(tuple(word))
            indices=list(range(3*M))+markers[j]
            for t,expect in [(2*j,int(fp)),(2*j+1,int(fm))]:
                # Build actual integral matrices from the actions of the literal binary link blocks.
                A=np.eye(N,dtype=np.int64)*q
                for (u,v),key in ops.items(): A[u,v]=A[v,u]=eta*scalar[key,t]
                C=A[np.ix_(indices,indices)]
                assert np.count_nonzero(A[np.ix_(indices,list(set(range(N))-set(indices)))])==0
                for p in (268435399,536870909):assert moddet(C,p)==expect%p
                factors.append(expect)
        allwords.append(tuple(decoded))
        print('n',n,'d',d,'layers',N,'seed',seed,'joins',len(joins),'factors',len(factors),'bits',factors[0].bit_length(),flush=True)
    assert all(u!=v for u,v in zip(*allwords))

for eta in (-1,1):check(5100,2320,eta)
print('Regular simultaneous-direction core checks passed.')
