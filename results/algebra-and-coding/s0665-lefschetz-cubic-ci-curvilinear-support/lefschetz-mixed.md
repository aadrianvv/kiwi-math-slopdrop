# Mixed curvilinear septic schemes with a component of length at least eight

Research note, 16 December 2026. Extends [the punctual septic result](lefschetz-punctual.md). Theorem: if Φ is a compressed ternary septic functional factoring through a length-ten scheme having a curvilinear component of length n≥8, its apolar algebra has SLP. This includes arbitrary jets, support geometry and weights of partitions (10),(9,1),(8,2),(8,1,1) over an algebraic closure. Any residual scheme of length two is reduced or curvilinear.

Use the n=10 proof for that case. For n=8 or 9 dehomogenize on a chart containing all support points. Let the local component have algebra D=K[t]/t^n and coordinates (X,Y,Z)=(1,t,f(t)), f=t^k+O(t^{k+1}), k≥2. Let D' be the residual algebra of dimension r=10−n, disjoint from the local support p. Cubic evaluation is an isomorphism S₃→D⊕D' by compression; evaluation in all higher degrees is onto. Thus the weight functional on D⊕D' is Frobenius, and has the form [t^{n−1}]ω(t)· on D with ω a unit, and a Frobenius functional φ' on D'. This again handles the degree-three pairing, while j=0 and 1 follow from pure powers and the ordinary Hessian theorem for an essential ternary form (Gordan–Noether, e.g. https://doi.org/10.1007/s00029-023-00882-7). Only the pairing with L³ on conics remains.

Conics inject on the local component: if a conic vanished there, multiply by a nonzero line vanishing on the residual length ≤2 scheme. Thus f²≠0. In fact k≤3: when n=8 this follows already, and when n=9,k=4 both YZ² and Z³ vanish locally, impossible since r=1. Let the local conic basis P_a be ordered by increasing distinct t-leading powers with leading coefficient one. Its orders B are
    k=2: B={0,1,2,3,4,h},   5≤h≤7;
    k=3: B={0,1,2,3,4,6}.
For n=9 a putative order eight gives two independent cubics by multiplication with Y and Z that vanish locally, excluding it. When k=2 choose P₂=Y², P₃=YZ, P₄=Z². The top conic P_h restricts on the tangent Z=0 to a nonzero scalar multiple of Y², since canceling its local order two requires a nonzero multiple of XZ−Y² (the independent remaining terms YZ,Z² have distinct orders). When k=3 take the monomial basis in valuation order; P₆=Z².

### Determinant bookkeeping

Put L=X+bλ^(−1)Y+cλ^(−k)Z, usually (b,c)=(2,1) for k=2 and (2,3) for k=3. As before rescale entry ab by λ^{n−1−a−b} (here a,b as indices only). The local summand M_λ is then regular at zero, with limit
    ω(0) M,   M_{uv}=[t^{n−1−u−v}] (1+bt+ct^k)^3,   u,v∈B.
Write U_a=P_a|_{D'}, and U for the matrix with columns U_a. The residual summand is
    R_λ=λ^{n−1} diag(λ^{−a}) Uᵀ C_λ U diag(λ^{−a}),
where C_λ is the Frobenius pairing φ'(L³·) in fixed coordinates on D'. In det(M_λ+R_λ), the term of rank zero (using no R factors) has order ≥0. The rank-one sum is the contraction of R with the cofactors of M_λ. If the entries of C_λ have poles at most D₀ and A is the largest a with U_a≠0, this sum has order ≥n−1−2A−D₀, with equality if the (A,A) term has exactly that order and det M[B minus A]≠0. This follows because every other pair of nonzero columns has smaller sum. Here and below brackets with an index set designate a principal submatrix.

When r=2 the remaining rank-two sum has order
    E=2(n−1)−2S−D₂,
provided det C_λ has pole order D₂, S is the largest sum of two independent U-column labels, and det M[J]≠0 for the four complementary labels J. Indeed each two-row/two-column minor of R is the product of the two U-minors, the displayed powers of λ and det C_λ. There is a unique maximizing independent pair: choose the largest nonzero label A, then the largest one independent of it. That choice is componentwise maximal among sorted independent pairs. The diagonal minor of this pair now gives the only possible leading term. J always includes 0: some conic nonzero at p vanishes on the residual scheme (take two suitable lines through its points, or two through the same point for a double). Thus U₀ is a combination of later columns. The residual linear evaluation is onto D', so U has rank r. Also D₂ is three times the sum of pole orders of the scalar L values at the residual points, counted with lengths: the determinant of multiplication on a local algebra is the residue value raised to its length. These expansions are ordinary complementary minor identities valid even if the local summand is singular.

The local minors used below are nonzero. For k=2, M is the binomial matrix binom(6,n−1−u−v). After reversing columns, the [nonintersecting-path argument](lefschetz-punctual-uniform.md) gives nonzero determinant whenever every opposite pair in the increasing list has sum between n−7 and n−1. This holds for n=8 and any four-label J containing zero: the largest is ≤7 and the two inner labels sum to ≤3+4=7. It also holds for n=8,J={0,…,4}, and for n=9 with omitted label h or 4. For k=3 use the following small direct integer checks:
* n=9, J={0,…,4}: 3475872 for (b,c)=(2,3).
* n=8, all four-label J containing zero from {0,1,2,3,4,6}, in lexicographic order: 316764,72936,14958,3412,−1800,3025,1788,1512,1296,36 for (2,3).
* n=8, J={0,…,4}: 108 for (b,c)=(0,1).

### Cases

1. n=9, residual simple q. If q lies off the tangent Z=0, let μ=k; then A≥2k by Z² and D₀=3μ. In fact A=h or 4 when k=2 and A=6 when k=3. If q lies on the tangent, then k=2 (otherwise Z³ vanishes everywhere), A=h, μ=1 and D₀=3. In all cases 8−2A−3μ<0, and the rank-one term has exactly this order by the indicated local minor and the nonzero scalar weight at q. It wins.

2. n=8, all residual support off the tangent. Then D₀=3k and D₂=6k, including for a nonreduced double point. Here A≥2k and S≥A+1: the positive-order conics evaluate onto D', since one can multiply arbitrary linear forms by a linear form through p that is a unit on D'. Therefore
    E−(7−2A−3k)≤7−2−3k<0,
and E<0. The rank-two term wins.

3. n=8, one simple residual point off and one on the tangent. For k=2, P_h and Z² give S=h+4, D₂=9, A=h, D₀=6. Thus E=−3−2h is strictly below zero and the rank-one bound 1−2h. For k=3 instead take (b,c)=(0,1), so L is identically 1 on the tangent point. Now D₂=9, S=6+2 since the highest on-tangent nonzero label is 2, and E=−11. The rank-one term from the off-tangent point and label A=6 has exact order 7−12−9=−14 using the minor 108, hence wins.

4. n=8, all residual support on the tangent. Here k=2, since for k=3 the cubic Z³ would vanish on both the length-eight component and the entire residual length-two scheme. If Z is a nonzero nilpotent in D', we have a transverse double point. Then D₀≤4 since Z²=0 there, D₂=6, and S=h+3 by the independent restrictions P_h,YZ and the vanishing restriction of Z². Hence E=2−2h<3−2h≤ord(rank-one sum), and E<0.

Finally suppose Z=0 on D'. The coordinate Y is a unit there. Then S=h+1: restrictions of labels ≥2 span Y², and XY,Y² span D'. Thus D₂=6 and E=6−2h. The (h,h) rank-one term, up to its nonzero constant and local cofactor, is
    λ^{7−2h} φ'(Y⁴(1+2λ^(−1)Y)^3).
If φ'(Y⁷)≠0 its order is 4−2h. Otherwise φ'(XY⁶)≠0, since Y⁷ and XY⁶ span D', and its order is 5−2h. No other pair ties it: the next possible nonzero label after h is at most 2, since YZ,Z² restrict to zero. In either event the rank-one term wins strictly. This exhausts length two and proves the claim.

The theorem makes no claim for septic functionals with no curvilinear component of length at least eight in a length-ten apolar scheme.

### Replay of the twelve non-binomial determinants

```python
from itertools import combinations, permutations
from math import comb

def minor(n, B, b, c):
    W = {k: sum(comb(3,i)*comb(3-i,j)*b**j*c**i
                for i in range(4) for j in range(4-i) if 3*i+j == k)
         for k in range(n)}
    ans = 0
    for p in permutations(B):
        term = (-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:])
        for x,y in zip(B,p):
            term *= W.get(n-1-x-y, 0)
        ans += term
    return ans

assert minor(9, [0,1,2,3,4], 2,3) == 3475872
L = [minor(8, J, 2,3) for J in combinations([0,1,2,3,4,6], 4) if 0 in J]
assert L == [316764,72936,14958,3412,-1800,3025,1788,1512,1296,36]
assert minor(8, [0,1,2,3,4], 0,1) == 108
```
