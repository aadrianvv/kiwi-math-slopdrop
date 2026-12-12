"""Replay for Wave 34.3 (standard library only, about 1 s).

1. f(n) for n <= 15 from exact descent-class counts beta_n(S) (dynamic programming),
   compared with the values in MathOverflow 419698.
2. The Boolean-lattice chain-parity reduction f(n) = 2^(n-1-m) * #{D subset B : odd chain count}
   for n <= 15 (h <= 4 binary ones), by brute force over D.
3. The two-rank GF(2) formula of Section 2 against the brute-force odd count for h = 3 (r = 1)
   and h = 4 (r = 1, 2), and for h = 5 (r = 2) against f(31) = 2^17 * 13 * 307
   (Chebikin-Ehrenborg-Pylyavskyy-Readdy, Table 1).
4. Arithmetic: the f(63) value of Section 3 equals Tikhomirov's 2^36 * 11 * 1031 * 2939
   (MO 419698 comment, 6 Apr 2022). The h = 6 evaluation itself is not recomputed here.
"""
import itertools
from math import comb
def beta(n,S):
    # number of perms of [n] with descent set exactly S; DP over relative rank of last element
    f=[1]  # length 1: one perm, last element rank 0 of 1
    for i in range(1,n):
        g=[0]*(i+1)
        pre=[0]
        for x in f: pre.append(pre[-1]+x)
        for j in range(i+1):  # new last element rank j among i+1
            if i in S: g[j]=pre[i]-pre[j]   # descent: previous rank >= j
            else: g[j]=pre[j]
        f=g
    return sum(f)
def fbrute(n):
    return sum(1 for mask in range(1<<(n-1)) if beta(n,{i+1 for i in range(n-1) if mask>>i&1})%2)
vals=[fbrute(n) for n in range(1,16)]
print(vals)
assert vals==[1,2,2,8,8,16,32,128,128,256,512,1024,2048,4096,7424]
# Boolean-lattice reduction: f(n)=2^{n-1-m} * #{D subset B: #chains(D) odd}
def proper(h): return [frozenset(c) for r in range(1,h) for c in itertools.combinations(range(h),r)]
def oddcount_brute(h):
    B=proper(h); m=len(B); B.sort(key=len)
    below=[[j for j in range(m) if B[j]<B[i]] for i in range(m)]
    cnt=0
    for mask in range(1<<m):
        L=[0]*m; tot=1
        for i in range(m):
            if mask>>i&1:
                L[i]=(1+sum(L[j] for j in below[i]))&1; tot+=L[i]
        cnt+=tot&1
    return cnt
def popc(n): return bin(n).count('1')
for n in range(1,16):
    h=popc(n); m=2**h-2
    assert fbrute(n)==2**(n-1-m)*oddcount_brute(h), n
print('reduction ok n<=15')
# two-rank formula
def gf2_solve_rank(Mrows, ncols, rhs):
    # rows as int bitmasks over ncols; return (rank, consistent, solution)
    rows=[(r,b) for r,b in zip(Mrows,rhs)]
    piv=[];rank=0;rws=list(rows)
    where={}
    for col in range(ncols):
        sel=None
        for i in range(rank,len(rws)):
            if rws[i][0]>>col&1: sel=i;break
        if sel is None: continue
        rws[rank],rws[sel]=rws[sel],rws[rank]
        for i in range(len(rws)):
            if i!=rank and rws[i][0]>>col&1:
                rws[i]=(rws[i][0]^rws[rank][0], rws[i][1]^rws[rank][1])
        where[col]=rank; rank+=1
    consistent=all(b==0 for r,b in rws[rank:])
    y=0
    for col,rw in where.items():
        if rws[rw][1]: y|=1<<col
    return rank,consistent,y
def twoformula(h,r):
    B=proper(h); X=[s for s in B if len(s)==r]; Y=[s for s in B if len(s)==r+1]
    Oth=[s for s in B if len(s) not in (r,r+1)]; Oth.sort(key=len)
    u,v,m=len(X),len(Y),len(B)
    total=0
    for mask in range(1<<len(Oth)):
        D=[Oth[i] for i in range(len(Oth)) if mask>>i&1]
        Dasc=sorted(D,key=len); Ld={}
        for W in Dasc: Ld[W]=(1+sum(Ld[V] for V in Dasc if V<W))&1
        Rd={}
        for W in sorted(D,key=len,reverse=True): Rd[W]=(1+sum(Rd[V] for V in D if W<V))&1
        L=lambda S:(1+sum(Ld[W] for W in D if W<S))&1
        R=lambda S:(1+sum(Rd[W] for W in D if S<W))&1
        c=(1+sum(Ld.values()))&1
        a=[L(S)*R(S)&1 for S in X]; b=[L(T)*R(T)&1 for T in Y]
        LX=[L(S) for S in X]; RY=[R(T) for T in Y]
        Mrows=[sum(1<<j for j,T in enumerate(Y) if S<T and LX[i] and RY[j]) for i,S in enumerate(X)]
        rk,c1,y0=gf2_solve_rank(Mrows,v,a)
        MTrows=[sum(1<<i for i in range(u) if Mrows[i]>>j&1) for j in range(v)]
        rk2,c2,_=gf2_solve_rank(MTrows,u,b)
        assert rk==rk2
        if c1 and c2:
            sgn=(c+sum(b[j] for j in range(v) if y0>>j&1))&1
            total+=(-1)**sgn*2**(u+v-rk)
    return (2**m-total)//2
for h in (3,4):
    for r in range(1,h-1):
        assert twoformula(h,r)==oddcount_brute(h),(h,r)
print('two-rank formula = brute odd count for h=3 (r=1), h=4 (r=1,2)')
o5=twoformula(5,2)
print('h=5 odd count',o5,'f(31)=',2**(31-1-30)*o5, 'CEPR/MO: 2^17*13*307=',2**17*13*307)
assert o5==2**17*13*307
assert 2290502554263486464==2**36*11*1031*2939==(2**62-30680909900414976)//2
print('f(63) of Section 3 equals Tikhomirov 2022 value 2^36*11*1031*2939')
