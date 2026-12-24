# Uniform punctual packet: all socle degrees above the low interpolation thresholds

This extends [the punctual septic argument](lefschetz-punctual.md) by the same mechanism. It includes compressed nonics and the flex subfamily of undecics on a single curvilinear scheme of minimal length; larger socle degrees have a plateau and are generally not compressed.

**Theorem.** Fix m∈{3,4,5}, N=binom(m+2,2). Let Φ be a ternary degree-e socle functional over characteristic zero, with
    e≥6 when m=3,   e≥9 when m=4,   e≥12 when m=5 (also e=11 when m=5,k≥3 as defined below).
Suppose dim A_m=N in its apolar algebra, and suppose Φ factors through a curvilinear scheme of length N supported at one point (over an extension is sufficient). Then A has SLP. Conversely the functional construction below with E_m=D and arbitrary unit ω gives exactly these hypotheses. No genericity of the scheme or weights is imposed.

### General scalar criterion

Use the normalized coordinates and [the septic proof](lefschetz-punctual.md) with D=K[t]/(t^N), f=t^k+O(t^{k+1}), e instead of 7 and m instead of 3. Write E_j⊂D for degree-j evaluations. Their first m+1 dimensions are binom(j+2,2) by injectivity, and E_j=D for j≥m. Every weight is Φ(g)=[t^{N−1}]ω(t)g(1,t,f(t)) with ω a unit, by perfect pairing and the dimension hypothesis in degree m. Thus the socle is nonzero; all symmetric pairings in degrees m≤j≤e/2 are perfect for unit linear evaluation, since both complementary spaces equal D. In fact dim A_j=min(binom(j+2,2),N,binom(e−j+2,2)) by perfect pairing. For j=0 pure powers suffice.

Let 1≤j<m, r=binom(j+2,2), p=e−2j, and B_j={a₀<…<a_{r−1}} be the pivot orders in E_j. The Laurent test L_λ=X+bλ^(−1)Y+cλ^(−k)Z, scaling entries by λ^{N−1−a_i−a_l}, gives limiting matrix ω(0) times
    M_{il}=[t^{N−1−a_i−a_l}] (1+bt+ct^k)^p.
Invertibility for *some* b,c (possibly depending on j) implies that the true determinant is nonzero. The product of these finitely many nonzero polynomials proves SLP as in the septic proof.

No unknown valuation list need be computed. The following inclusions hold:
    D_{j,k}={a+kb : 0≤b≤j, 0≤a≤j−b} ⊆ B_j ⊆ {0,…,N−1−k(m−j)}.
The first follows by taking monomials, the second by multiplying the pivot polynomial by Z^{m−j} and using injectivity in degree m. Also k≤floor((N−1)/m) by f^m≠0. Thus k∈{2,3} if m=3 or 4 and k∈{2,3,4} if m=5.

### A combinatorial cover for every large p and the full k=2 family

The pivot list contains the consecutive indices 0,…,floor((r−1)/2). For k=2 it contains 0,…,2j and j≤4. For k=3 use 0,…,3j−2 and {3j}, checking j=1 separately if desired. For k=4 the sets listed below or the monomial products give the assertion immediately for j=1,2,3,4. Hence
    0≤N−1−a_i−a_{r−1−i}≤N−r.
Indeed the smaller-index member equals its index, and any pivot a_l lies between l and N−r+l.

If p≥N−r, take (b,c)=(1,0). For k=2 one may instead take (2,1) as soon as 2p≥N−r, which holds over the whole stated range. To check the latter at the lower e bounds: for m=3 and j=1,2 the gaps N−r are 7,4 versus 2p≥8,4; for m=4 and j=1,2,3 the gaps are 12,9,5 versus 2p≥14,10,6; for m=5,k=2 and j=1,2,3,4 the gaps are 18,15,11,6 versus 2p≥20,16,12,8.


In either applicable case set P=p or 2p respectively. After reversing columns, the determinant is the binomial path minor from positions a_i to N−1−a_{r−1−i}, in P steps each 0 or 1. Sources and destinations are strictly increasing, and every displacement is in [0,P]. Nonintersecting paths exist, for instance use the increasing positions max(a_i,N−1−a_{r−1−i}−P+s) at time s; all intersecting families cancel by swapping tails at the first meeting in the determinant. Thus the column-reversed determinant is positive.

### Exact small k≥3 residual pass

For clarity the following are *supersets* of the possible lists, not realizability assertions. All are the monomial sets D_{j,k} plus any required number of distinct indices from 0 through N−1−k(m−j) not already present. Explicitly:
* For k=3 and j=1,2 the lists are {0,1,3} and {0,1,2,3,4,6}. For j=3 (m=4,5) add one index to {0,…,7,9}, from {8,10,11} or {8,10,…,14} respectively. For j=4 (m=5) add three indices to {0,…,10,12} from {11,13,…,17}.
* For k=4 (m=5), the lists for j=1,2,3 are {0,1,4}, {0,1,2,4,5,8}, {0,1,2,3,4,5,6,8,9,12}. At j=4 add one index to {0,…,10,12,13,16} from {11,14,15}.

For the remaining p from e_min−2j through N−r−1, (b,c)=(2,3) works for every list. Here is the fast exact replay; all arithmetic is integral. The successive outputs (number of lists,number of nonzero determinants) are (1,3),(1,2), (1,5),(1,4),(3,6), (1,9),(1,8),(6,36),(20,60), (1,9),(1,8),(1,6),(3,9). These 165 determinants include all k≥3 cases not covered by the Pascal argument.

```python
from itertools import combinations
from math import comb
def det(A):
    n=len(A)
    sign=prev=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None: return 0
        if i!=j:
            A[i],A[j]=A[j],A[i]
            sign=-sign
        v=A[i][i]
        for h in range(i+1,n):
            for l in range(i+1,n):
                z=A[h][l]*v-A[h][i]*A[i][l]
                assert z%prev==0
                A[h][l]=z//prev
        prev=v
    return sign*A[-1][-1]
for m in (3,4,5):
    N=comb(m+2,2)
    e0=2*m+(m!=3)
    for k in range(3,(N-1)//m+1):
        for j in range(1,m):
            r=comb(j+2,2)
            D={a+k*b for b in range(j+1) for a in range(j-b+1)}
            M=N-1-k*(m-j)
            assert max(D)<=M
            V=[sorted(D.union(extra)) for extra in
               combinations(sorted(set(range(M+1))-D),r-len(D))]
            cnt=0
            for p in range(e0-2*j,N-r):
                W=[0]*N
                for b in range(p+1):
                    for a in range(p-b+1):
                        z=k*b+a
                        if z<N: W[z]+=comb(p,b)*comb(p-b,a)*3**b*2**a
                for B in V:
                    A=[[W[N-1-u-v] if u+v<N else 0 for v in B] for u in B]
                    assert det(A)!=0
                    cnt+=1
            print(m,k,j,len(V),cnt)
```

For nonemptiness at every m take the linear evaluation span of 1,t,(1+t)^{m+1}; subtract the constant and linear terms in the last coordinate to normalize. Products span the powers (1+t)^{a+(m+1)b} for a+b≤m. These N exponents are distinct, and their truncated coefficient determinant is Vandermonde up to nonzero column factors, proving E_m=D. Any unit ω works. The length-N scheme is unique for e≥2m+1 by the same degree-(m+1) argument as for the septic; uniqueness is not claimed by that argument at e=2m.
