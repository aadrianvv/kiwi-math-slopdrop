> **ID:** `Wave 52.6` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2021
> **Target / Source:** [Math StackExchange 4082065 (regular k-gons in centered n-gons)](https://math.stackexchange.com/questions/4082065/when-is-it-possible-to-find-a-regular-k-gon-in-a-centered-n-gon)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Original 2021 MSE thread links prior n=3,4,6 cases; retained scope is the uniform arbitrary-n classification.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-52-6.md)

---

# Regular polygons in centered polygonal grids

## Theorem

[Peter Kagey's 2021 question](https://math.stackexchange.com/questions/4082065/when-is-it-possible-to-find-a-regular-k-gon-in-a-centered-n-gon), also posed from his [research writeup](https://peterkagey.com/blog/2021/04/polytopes-in-the-grid/), has the following exact answer. For n,k≥3 and integral L≥1, the centered n-gon with L layers contains a regular k-gon if and only if

```math
k \mid n,\qquad \text{or}\qquad (n,k)=(3,6)\text{ and }L\ge 2.
```

Source definition (Kagey, MSE 4082065, 29 March 2021; the question has no answers as of December 2026): for $`n\ge3`$ the centered $`n`$-gon with $`L`$ layers is the origin together with the points $`\alpha\zeta_n^j+\beta\zeta_n^{j+1}`$, $`0\le j<n`$, $`1\le\alpha\le L`$, $`0\le\beta\le L-\alpha`$ (integers). The question: "For a given integer $`k\ge3`$, what are the conditions on $`n`$ and $`L`$ such that it is possible to find $`k`$ points that form a regular $`k`$-gon in the centered $`n`$-gon with $`L`$ layers? Besides the hexagon in the centered 3-gon, are there any examples of $`k`$-gons in a centered $`n`$-gon where $`k\nmid n`$?" The theorem above answers both parts in full.

The theorem allows all centers and orientations. There are no other exceptional nondivisibility cases. The root-of-unity algebra alone does not give the second assertion; the positive, adjacent-ray structure of the centered grid is used below.

Let ζ=exp(2πi/n). A centered-grid point is 0 or a nonnegative integer combination of two consecutive rays ζ^j,ζ^(j+1), with coefficient sum at most L. Use its nonnegative coefficient vector on the n-cycle, supported on one edge or vertex (or empty). This representation is unique geometrically, since the sectors have angle less than π and disjoint interiors, and a point on a common ray uses just that ray.

## A rigidity lemma for pair sums in odd order

**Lemma.** For odd n≥5, if two pairs of grid points have the same complex sum, then their two summed coefficient vectors on the n-cycle are identical. This holds even with nonnegative rational coefficients and no layer limit.

Cancel common coefficients from the equation. Each sign side of the resulting homogeneous relation is supported on at most two edges of the n-cycle, has at most four nonzero terms, and has at most two terms in any one residue class modulo any nontrivial divisor of n. The latter fact holds because the ends of each edge are in different residue classes.

We use the short-relation consequence of [Mann's theorem](https://doi.org/10.1112/S0025579300005210): a rational linear relation among at most four distinct roots of unity of odd order, if it is nonempty and has no vanishing proper subsum, must be a scalar multiple of the equal-coefficient triangle. Indeed, the ratios of roots in such a relation have order dividing the product of primes at most four, and since the orders here are odd the ratios must be cube roots. Two distinct odd-order roots cannot be rational multiples. Thus the minimal relation has exactly three terms, all of the same sign. In particular, a relation with at most two terms of each sign and at most four terms overall cannot vanish. A useful further consequence is that if two distinct odd-order roots with rational nonzero coefficients sum to a nonzero rational multiple of a third one, then all three roots are different and both coefficients have sign opposite to that third coefficient.

If a prime p divides n at least twice, use [Q(ζ_n):Q(ζ_(n/p))]=p. Writing ζ_n^j=ζ_n^r(ζ_n^p)^u for r in 0,…,p−1 gives p independent groups over the smaller field. Each group must vanish independently, but it has at most two terms of each sign. The short-relation consequence forbids any nonzero group. This proves the lemma in the non-squarefree case.

Suppose now that n is squarefree. If n is prime, the only linear dependence over Q among its n powers is their all-ones sum, which has n>4 coefficients of one sign. Otherwise take a prime p≥5 dividing n, and set m=n/p≥3. Decompose each power into its p- and m-root parts using the Chinese remainder theorem:

```math
\zeta_n^j = \zeta_p^{a(j)} \zeta_m^{b(j)},
```

where a(j),b(j) are invertible multiples of j modulo p and m, respectively. The p coefficient groups, now in Q(ζ_m), must all be the same number C, because the minimal polynomial of ζ_p over Q(ζ_m) is 1+X+⋯+X^(p−1). If C=0, apply the short-relation consequence in each residue modulo p as before.

If C≠0, each of the p groups is nonempty; since there are at most eight terms total, p is 5 or 7, and at least 2p−8 groups are singletons. After changing all signs if necessary, singleton coefficients have positive sign and their m-root factors are all identical: equality of rational multiples of odd-order roots forces equality of the roots and coefficients. Hence all singleton exponents j agree modulo m, and there are at most two of them (one from each adjacent edge on that sign side). This rules out p=7. For p=5 there are exactly two singleton groups and three doubletons. Within a doubleton the two m-roots are distinct (the CRT) and their combination equals C, the common singleton term. The three-term consequence just stated forces both doubleton coefficients to have negative sign. This would give six negative terms, exceeding four. Thus C≠0 is impossible. The rigidity lemma follows.

## Applying the rigidity

Any regular k-gon among the points gives ζ_k in Q(ζ_n) by taking the ratio of successive oriented nonzero sides. In particular Q(ζ_lcm(n,k))=Q(ζ_n), so their degrees agree. Since n divides lcm(n,k), the formula for the totient shows that lcm(n,k)=n, except that it can also be 2n when n is odd. Thus the only nontrivial possibility is odd n, even k dividing 2n but not n, so k≥6.

Assume n odd and at least five. A regular even polygon has a common pair sum between any opposite vertices. By the lemma, the formal sum of their two coefficient vectors must be the same nonnegative vector C for every opposite pair. Its support has at most four positions on the n-cycle. All vertices and their partners come from splitting C into two vectors supported on adjacent pairs or single rays. We treat the possible support sizes.

- At most one supporting ray gives collinear points.
- With two rays that are not neighbors, opposite vertices must each use one ray, with its uniquely fixed coefficient, giving at most two points. With two adjacent rays, rotate them to 1,ζ and let V=Q+Qζ. Every side vector of the polygon is in this rational vector space of dimension two. If its first side vector is z, the elements zζ_k^i all lie in V, so φ(k)≤2, hence k=6 in the remaining even case. Moreover zQ(ζ_6)=V and 1∈V imply V=Q(ζ_6) (if 1=zt with t in that field then z is itself in the field). This would give ζ_6=a+bζ for rationals a,b with b≠0. Real parts then force cos(2π/n) rational. The number 2cos(2π/n) is an algebraic integer, hence would be an integer; for odd n≥5 this is impossible (its only possible integer values 0 or 1 in [0,2) give n=4 or 6). So this case fails too.
- With three supporting rays and at most one neighboring pair, a split must place that entire pair on one side and the isolated ray on the other, giving at most two points. With two neighboring pairs the three rays form a path in the n-cycle. The two end-ray coefficients are fixed and belong in their entirety to opposite vertices of each pair (neither side can contain both ends). Only the middle-ray coefficient can vary. Hence all admissible points lie on two parallel lines, each intersecting the polygon's circle in at most two points.
- With four supporting rays both sides must use disjoint adjacent pairs with exactly their fixed coefficients. The induced subgraph on four vertices of an n-cycle for n≥5 is a union of paths and has at most one perfect matching. Thus there are at most two admissible points.

All cases preclude a regular polygon of even order at least six. For n=3, a hexagon is realized in layer two by the six points ±ζ_3^j: each negative root is the sum of the other two positive roots. Layer one has only four points. Finally, whenever k divides n the regularly spaced k vertices among the first layer give a solution. This proves the stated conditions.

## Prior work and what is new

- **Field restriction.** That the vertices of a regular $`k`$-gon in $`\mathbb Q(\zeta_n)`$ force $`\zeta_k\in\mathbb Q(\zeta_n)`$, i.e. $`k\mid n`$ or ($`n`$ odd and $`k\mid 2n`$), is standard; the field inclusion criterion is e.g. Lemma 2.6 of C. Huck, *A note on affinely regular polygons*, arXiv:0801.3218 (Eur. J. Combin. 2009). For $`n\in\{3,4,6\}`$ the grids lie in the triangular or square lattice, where the classical lattice arguments (crystallographic restriction; the posts of J. D. Hamkins linked in a comment on the question) already settle everything except the hexagon in the centered triangle, which the asker records.
- **Mann's theorem.** H. B. Mann, *On linear relations between roots of unity*, Mathematika 12 (1965) 107–117, Theorem 1 (minimal rational relations among $`k`$ roots of unity have ratios of order dividing the product of the primes $`\le k`$), used here only for $`k\le4`$.
- **What is new.** The pair-sum rigidity lemma for odd $`n\ge5`$ (sparse positive supports on the $`n`$-cycle) and the case analysis that excludes regular $`2d`$-gons ($`d\mid n`$ odd) with arbitrary center from the positive adjacent-ray grid. Searches of arXiv, Zenodo, MSE/MO and OEIS (recorded in the review report) found no earlier answer to the question; this is a negative search result, not a priority certificate.
- **Computation.** None; the proof is purely algebraic (`computation_role: NONE`).

## Novelty and checks

Known: field restriction and the square/triangular lattice arguments in the discussion of the question. The sparse positive pair-sum rigidity and its consequence excluding off-center larger polygons are the new argument. Exact source ID, question wording, author-page, public proof repository and earlier-wave searches did not locate the full classification. Initial floating searches are retained only as exploratory evidence. The proof above is analytic and independent of them.
