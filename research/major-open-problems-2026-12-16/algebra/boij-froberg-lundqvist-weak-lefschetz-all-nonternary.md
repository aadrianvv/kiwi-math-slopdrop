# Weak Lefschetz for powers of equigenerated monomial complete intersections: the complete nonternary classification

Research proof, 19 December 2026.

Let \(T_{n,d,k}=K[x_1,\ldots,x_n]/(x_1^d,\ldots,x_n^d)^k\) in characteristic zero. In \(n\ge4\), the nontrivial cases \(d,k\ge2\) with the weak Lefschetz property (WLP) are exactly:

| Parameters | WLP cases |
|---|---|
| \(d=2\) | \(n=4\), \(k\le3\); \(n=5\), \(k\le7\); \(n=7\), \(k\le4\); odd \(n\ge9\), \(k\le3\); even \(n\ge6\), \(k=2\) |
| \(d=3\) | \(k=2\), every \(n\) |
| \(d=4\) | \(k=2\) for \(n=4\) or any odd \(n\), and \(k=3\) only for \(n=5\) |
| \(d=6\) | \(k=2\) only for \(n=5,7\) |

All other rows are negative. As usual \(d=1\) and \(k=1\) are positive in every \(n\) in characteristic zero, and \(n\le2\) is always positive by the classical binary theorem. This answers the WLP side of [Fröberg–Lundqvist–Oneto–Shapiro's Problem H (2018), §2.3](https://amj.math.stonybrook.edu/pdf-Springer-final/018-0088.pdf#page=12) in every codimension other than three. The ternary cases \(d\le2\) or \(k\le2\) are already classified; the remaining ternary conjecture is not asserted here. This belongs to the single Problem H project with the all-characteristic strong-property and the earlier square and quadratic slices. [Boij–Fröberg–Lundqvist](https://arxiv.org/pdf/1612.00411v1#page=10) gave the prior large-\(k\) obstruction (Theorem 16), several computations (Table 1) and exact \(n=4,d\in\{2,3,4\}\) and \(n=5,d=2\) results (Theorem 21). Their large-codimension prediction in arXiv v1 misses the additional positive pair \((d,k)=(4,2)\) for odd \(n\ge11\); it appears in the complete square classification linked below. The v1 small table also includes the false positive \((n,d,k)=(6,2,3)\), corrected in the quadratic-power analysis. The already-known positive \(n=5,d=4,k=3\) is verified again below for completeness.

## 1. The last mixed layer controls WLP and makes the power list monotone

Let \(m=d-1,\ D=nm,\ \epsilon=D\bmod2\). Work over \(\mathbb C\), as actual matrices are integral. With \(y_j=x_j^d\), write \(Y_r\) for degree-\(r\) forms in the formal variables \(y\). Let \(B=(\mathbb C[x]/x^d)^{\otimes n}=V_m^{\otimes n}\), where \(V_h=\operatorname{Sym}^h\mathbb C^2\) is the spin of highest weight \(h\) in our convention. The algebra is \(\bigoplus_{r=0}^{k-1} Y_r\otimes B(-dr)\) as a graded vector space, with \(L=\sum x_j\) acting by raising \(E\) in each layer plus a transfer \(Q(y)=\sum_j y_j Q_j\) to the next, where \(Q_j\) replaces \(x_j^m\) by \(1\) in the \(j\)-th factor, and kills the other powers of \(x_j\). This is the same construction used in [the square proof, §1](boij-froberg-lundqvist-weak-lefschetz-squares-positive-classification.md).

Consider the degree pair \(i_*\to i_*+1\) with
\[
             i_*=(D+2d(k-1)-2-\epsilon)/2.
\]
At this pair every layer but the last has surjective diagonal raising map; the \(B\)-weight in the layer \(p\) below the last is \(2dp-2-\epsilon\). The last source weight is \(-2-\epsilon\), so its diagonal is injective with cokernel the lowest-weight space of the spins \(V_\epsilon\). Denote this space by \(C_\epsilon\). In the subsequent degree pairs all diagonals are surjective: every source weight is at least \(-1\).

The map at \(i_*\) always has a cokernel for every \(n\ge4,d\ge2,k\ge2\). To see this, project the last layer to \(Y_{k-1}\otimes C_\epsilon\) using an invariant Hermitian product for the compact form with \(E^*=F\). Evaluating its auxiliary variables at \(y=s=(1,(-1)^{m+1},0,\ldots,0)\), its possible image comes only from \(Q(s)\) applied to a vector in the penultimate layer. Take the pair singlet \(b\in(V_m\otimes V_m)^{SL_2}\) in the first two factors. It flips by \((-1)^m\), as represented by the bracket power \([12]^m\). The two adjoints \(Q_1^*,Q_2^*\) send \(b\) to proportional top-top vectors with that ratio, because they only take the terms with their local coordinate at bottom weight. Thus \(Q(s)^*b=0\). Tensor \(b\) with any nonzero lowest vector of a spin \(V_\epsilon\) in the \(n-2\) remaining factors. Such a spin exists: pair the factors into singlets when their number is even; when odd it is at least three, and \(V_m^{\otimes3}\) contains \(V_0\) for even \(m\) (use intermediate weight \(m\)), or \(V_1\) for odd \(m\) (use intermediate weight \(m-1\)); pair the remaining factors. The tensor is a nonzero vector of \(C_\epsilon\) annihilated by \(Q(s)^*\). Evaluation at the nonzero \(s\) maps \(Y_{k-1}\) onto the scalar field. This proves non-surjectivity at \(i_*\), independently of the two Hilbert dimensions.

Therefore WLP is equivalent to injectivity at \(i_*\). For the reverse implication, each earlier kernel could be prolonged by multiplying by variables to a nonzero kernel vector in degree \(i_*\): in degrees below the top \(D+d(k-1)\) every surviving monomial extends by at least one variable. If a residue modulo \(d\) is below \(d-1\), use that coordinate; if all residues equal \(d-1\), the floor sum is at most \(k-2\) below the top. In a nonzero linear combination a chosen extended term cannot cancel under the same variable multiplication. All subsequent maps are surjective as above. Conversely noninjectivity at \(i_*\) gives both defects for \(L\); existence of another weak Lefschetz form would imply one on the dense diagonal torus by openness, impossible. Finally every kernel at \(i_*(k)\) propagates to all larger powers \(k+u\) by multiplication by \(x_1^{du}\): it injectively shifts all floor sums by \(u\) and commutes with \(L\), and \(i_*(k+u)=i_*(k)+du\). In particular the WLP powers form an initial interval for every fixed \(n\ge4,d\ge2\).

## 2. A uniform spin-support obstruction

Eliminate the earlier surjective diagonals in the last mixed pair by solving each using the canonical right inverse of \(E\), obtained by taking the orthogonal complement to its kernel. The free variables are the earlier diagonal kernels, and their residual image is the final forcing projected to \(Y_{k-1}\otimes C_\epsilon\). A kernel vector from layer \(k-1-p\) has spin \(h=2dp-2-\epsilon\). Every individual path to the last layer applies \(p\) operators \(Q_j\), with intervening right inverses. At most \(p\) sites are touched, and the operators preserve the spin in the rest factors, including the inverses since the rest-factor projections commute with \(E\) and its adjoint. The active factors have highest spin at most \(pm\). To support this source a rest spin is at least \(h-pm\); to hit the target it is at most \(\epsilon+pm\). The ranges are disjoint when \(p>1+\epsilon\), so this entire source has zero residual image. It then lifts to a nonzero kernel of \(L\). The tensor \(V_m^{\otimes n}\), for \(n\ge2\), contains all nonnegative spins up to \(nm\) of parity \(nm\), by successive Clebsch–Gordan (the admissible intervals union without gaps of that parity). Hence:
\[
\begin{array}{ll}
 \epsilon=0:&\text{failure for }k\ge3,\quad D\ge4d-2;\\
 \epsilon=1:&\text{failure for }k\ge4,\quad D\ge6d-3 .
\end{array}
\]
In each case use the first available \(p=2\) or \(p=3\), respectively. The cokernel in §1 applies regardless of the dimension comparison.

For the remaining infinite family take odd \(n,m\), \(k=3\). The bottom source at the last mixed degree has spin \(4m+1\), and its two-step path cannot hit the spin-one target using only one site. For a path using two distinct sites \(a,b\), the active maximal spin is \(2m\), so the only allowed rest spin is \(2m+1\), with active spin \(2m\). In the invariant-polynomial realization of the bottom highest-weight space \(M_{4m+1}\) of multidegree \((4m+1,m,\ldots,m)\), that rest-spin component is exactly the subspace divisible by \([0a]^m[0b]^m\), where \(0\) is the external slot. Indeed these two bracket powers pair the two local copies with the top symmetric power of weight \(2m\), and the residual polynomial is a rest covariant of external weight \(2m+1\). Their product realizes the highest total spin \(4m+1\). Multiplication by the brackets is injective, and the dimension is precisely the rest-spin multiplicity, since the local top component and its Clebsch–Gordan top coupling both have multiplicity one. Thus the image of the adjoint of the two-step transfer lies in the sum of these divisibility subspaces over all pairs. This only uses a necessary support condition, not any assertion about the coupling constants.

When \(m\ge3\) and \(n(m-2)\ge4m-1\), this sum is proper. Choose \((n-3)/2\) disjoint pairs, with exponents \(0\le c\le m-2\) summing to \((m+5)/2\), possible by the inequality. A pair \(a,b\) contributes \([0a]^c[0b]^c[ab]^{m-c}\); after fixing \(u_0=(1,0)\), split the last bracket so both sites receive at least one factor \(z_i\) in \(u_i=(z_i,w_i)\). On the last three sites take external exponents \((m-2,m-1,m-1)\) and bracket once from the first site to each of the other two. Choose the \(z\) contribution at each of those two leaves. The total external degree is \(m+5+3m-4=4m+1\); each internal degree is \(m\). The indicated monomial has a unique nonzero coefficient (pairs are disjoint and the leaf choices are forced), and every site except the center of the triangle has positive \(z_i\)-exponent. No term divisible by any \(w_a^m w_b^m\) can have this monomial. The adjoint therefore misses an element of \(M_{4m+1}\), giving a nonzero kernel of the bottom residual transfer and of \(L\). This excludes in particular \(d=4,\ k=3\) for all odd \(n\ge11\), and \(d=6,\ k=3,\ n=7\).

## 3. Exhaustion and the finite census

Use [the complete square classification](boij-froberg-lundqvist-weak-lefschetz-all-monomial-ci-squares.md) and monotone failure from §1; only its square-positive pairs can have higher positive powers. Also use [the complete quadratic-power classification](boij-froberg-lundqvist-weak-lefschetz-all-quadratic-powers.md) for \(d=2\). For \(d=3\), §2 excludes \(k\ge3\) for \(n\ge5\); \(n=4,d=3\) and \(n=4,d=4\) are the earlier Theorem 21. For \(d=4\) and odd \(n\ge11\), §2 excludes \(k=3\) and hence every higher power. The remaining exclusions at the indicated least powers are certified by dimensions of the \(S_n\)-invariant subspaces of the two degrees, computed as follows.

The monomial basis is permuted, so the invariant dimension equals the number of sorted nonincreasing exponent tuples of the given degree with floor sum less than \(k\). The displayed counts are split by floor sums \(0,\ldots,k-1\). They may be obtained by recursively appending \(a\) from \(0\) up to the minimum of the preceding exponent and the remaining degree, retaining only floor sum below \(k\). The [standalone replay](boij-froberg-lundqvist-weak-lefschetz-nonternary-replay.js) verifies every entry.
 
| \(n,d,k\) | \(i_*\) | Invariant source counts | Invariant target counts |
|---|---:|---|---|
| \(5,4,4\) | \(18\) | \((0,2,32,79)\) | \((0,1,24,86)\) |
| \(7,4,3\) | \(17\) | \((4,27,83)\) | \((3,23,87)\) |
| \(9,4,3\) | \(20\) | \((8,45,141)\) | \((7,41,145)\) |
| \(5,6,3\) | \(23\) | \((2,42,163)\) | \((1,33,171)\) |
| \(7,6,3\) | \(28\) | \((13,142,543)\) | \((10,124,559)\) |

In each row the source total exceeds the target total, so equivariance gives a kernel, and §1 propagates the failure to all higher powers. (The last row also has the structural proof in §2.)

The remaining positive case \(n=5,d=4,k=3\) is reported in the earlier Table 1 and has the direct modular certificate in the same replay: the true monomial multiplication matrix \(T_{14}\to T_{15}\) has \(2{,}651\) rows and \(2{,}535\) columns and rank \(2{,}535\) modulo \(1009\). Integral entries certify characteristic-zero injectivity, and §1 gives WLP. This exhausts \(n\ge4\).

Each characteristic-zero negative case also fails over every positive characteristic: deficiency of the integer matrix for \(\sum x_i\) persists after reduction, and the open diagonal torus argument applies over the algebraic closure. No positive-characteristic WLP criterion is asserted.
