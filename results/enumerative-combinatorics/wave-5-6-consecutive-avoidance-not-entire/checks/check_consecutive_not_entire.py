from itertools import permutations
from math import factorial, prod

def st(w):
    return tuple(sorted(w).index(x)+1 for x in w)

sig=(2,5,4,1,6,3)
block=(3,6,5,2,7,4,1,8)
assert [d for d in range(1,6) if st(sig[:-d]) == st(sig[d:])] == [3,5]
for ell in range(1,20):
    n=8*ell+1
    w=(block*(ell+1))[:n]
    starts=[8*j+d for j in range(ell) for d in (0,3)]
    assert starts[0]==0 and starts[-1]+6==n
    assert all(j-i in (3,5) for i,j in zip(starts,starts[1:]))
    assert all(st(w[i:i+6])==sig for i in starts)
    assert prod(factorial(w.count(i)) for i in block)*8**n>=factorial(n)

clusters=0
for w in permutations(range(9)):
    w1=(st(w[:6])==sig and st(w[3:])==sig)
    clusters+=w1
assert clusters>=2  # 2! assignments for the twice-used symbol in the prefix.
print(f"Verified the shift set, 19 periodic constructions, and {clusters} exact length-9 clusters.")

def inflate(p,b,tau):
    return tuple((v-1)*b+x for v in p for x in tau)

for b in range(5,42,2):
    tau=(2,b,1)+tuple(range(b-1,2,-1))
    w=inflate(sig,b,tau)
    B=inflate(block,b,tau)
    assert len(w)==6*b and len(B)==8*b
    assert [d for d in range(1,6*b) if st(w[:-d]) == st(w[d:])] == [3*b,5*b,6*b-1]
    assert st(B[:6*b])==w and st((B+B)[3*b:9*b])==w
print("Verified exact odd-shift sets and periodic windows for 19 inflated patterns.")

def periodic_block(first, second, period, offset):
    P=list(range(len(first)))
    Q=[(i+offset)%period for i in range(len(second))]
    A=[i for v,i in sorted(zip(first,P))]
    B=[i for v,i in sorted(zip(second,Q))]
    common=set(P)&set(Q)
    shared=[i for i in A if i in common]
    assert shared==[i for i in B if i in common]
    result=[]
    for i in shared:
        j=A.index(i);k=B.index(i)
        result+=A[:j]+B[:k]+[i]
        A=A[j+1:];B=B[k+1:]
    result+=A+B
    assert sorted(result)==list(range(period))
    return tuple(result.index(i)+1 for i in range(period))

covered=0
for m in range(6,250):
    d=(m-1)&(-(m-1))
    if (m-1)//d<5:continue
    h=2*d+1
    sig=(2,)+tuple(range(m-1,h,-1))+(1,m)+tuple(range(h,2,-1))
    assert len(sig)==m and sorted(sig)==list(range(1,m+1))
    p,q=m-h,m-1
    assert [i for i in range(1,m) if st(sig[:-i])==st(sig[i:])]==[p,q]
    B=periodic_block(sig,sig,p+q,p)
    assert st(B[:m])==sig and st((B+B)[p:p+m])==sig
    assert p%d==q%d==0 and (p//d)%2==(q//d)%2==1
    covered+=1
print(f"Verified the density-one construction on {covered} pattern lengths below 250.")
