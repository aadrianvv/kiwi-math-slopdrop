# A crowding bound for the degree of Speyer's g-polynomial

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/p2k.md)

This extends the known top-coefficient vanishing criterion to every degree.

*Setup and notation (added in the verification campaign).* $`M`$ is a matroid on a finite set $`E`$, $`|E|=n`$, with rank $`r`$, corank $`c=n-r`$ and rank function $`r_M`$. $`g_M(t)=\sum_ig_i(M)t^i`$ is Speyer's $`g`$-polynomial in the normalization of [Fink–Shaw–Speyer, arXiv:2411.19521v2](https://arxiv.org/abs/2411.19521) (FSS), so that $`g_1=\beta`$, $`g_M=0`$ if $`M`$ has a loop or coloop, $`g`$ is multiplicative over direct sums, and $`\deg g_M\le\min(r,c)`$. The top coefficient is $`\omega(M)=g_r(M)`$. The *crowding* of $`A\subseteq E`$ is $`|A|-2r_M(A)`$ (FSS §10); $`E`$ has crowding $`n-2r=c-r`$. A set is a *union of connected components* (a summand) of $`M`$ iff $`r_M(A)+r_M(E-A)=r_M(E)`$. $`\mathrm{Berg}(N)`$ is the Bergman fan of a loopless matroid $`N`$ on $`B`$ (the $`z\in\mathbb R^B`$ for which the initial matroid $`\mathrm{gr}_z(N)`$ is loopless), and $`\mathrm{Berg}^{\ell}(N)`$ is the set of $`z`$ for which $`\mathrm{gr}_z(N)`$ has at most $`\ell`$ loops (FSS §3), both with their constant-vector lineality.

*Use elsewhere.* [The penultimate theorem](penultimate.md) (P2b) applies the theorem with $`i=r-1`$ to a connected $`M`$ with $`2\le r\le c`$ and no two disjoint bases. The base-packing theorem then gives $`X`$ with crowding at least $`n-2r+1=c-(r-1)`$. If the crowding is larger, the first clause applies. If it is equal, $`X`$ is proper and nonempty (since $`E`$ has crowding $`c-r`$ and $`\varnothing`$ has crowding $`0`$), so it is not a union of components of the connected $`M`$, and the second clause applies. Either way $`g_{r-1}(M)=0`$. The proof below covers this case through the connected route ($`M`$ connected, so FSS Lemma 4.1 applies verbatim).

**Theorem.** Let M have rank r and corank c, and let 1 ≤ i ≤ min(r,c). If any subset A satisfies |A|−2r_M(A)>c−i, then g_i(M)=0. The coefficient is also zero when |A|−2r_M(A)=c−i and A is not a union of connected components of M. In particular for connected M on at least two elements,
`deg(g_M) ≤ min(r,c, c−1−max_{empty ≠ A ⊊ E} (|A|−2r_M(A)))`.
The bound is dual invariant: for A* = E−A, the crowding in M* is r−c plus the crowding of A in M.

## 1. The local restriction bound

For any loopless matroid N on B, let Berg^ell(N) be the ell-thickened Bergman fan, including its constant-vector lineality. For nonempty X ⊆ B, its coordinate projection to R^X lies in Berg^ell(N|X). Indeed a loop in a graded restriction means that the element is spanned by higher-weight elements of X; it is then also spanned by higher-weight elements of B and hence a loop of the full graded matroid. This works for all ties, in particular on all faces of the fans. The projected dimension is consequently at most rank_N(X)+ell. Directly, the weight levels that increase rank number at most rank_N(X); each other nonempty level supplies at least one of the allowed ell graded loops.

If Berg(N) and Berg^ell(N) have nonzero stable intersection, a generic translate intersects their supports. Projecting the difference of the supports to R^X gives a set that must contain a generic vector. The difference is a finite union of cones whose linear spans have dimension at most 2rank_N(X)+ell−1, because both projected spans share the constant line. Thus for every nonempty X,
`|X|−2rank_N(X) ≤ ell−1.`
The statement also holds for a singleton interval N; for ell outside its possible range the same dimension upper bound is valid, and a negative ell is the zero weight. This argument uses dimensional necessity only, not a converse.

## 2. Apply the local test to a single nonzero flag

Ignore loops and coloops, for which g vanishes. Apply [Fink–Shaw–Speyer, corrected v2, Theorem 3.8 and the calculation of Lemma 4.1](https://arxiv.org/html/2411.19521v2#S4). Apart from the global component sign in Theorem 3.8, the coefficient is a stable intersection of a signed weight supported on flags of flats of length p−1=r−i and a thickened dual Bergman fan. If the coefficient is nonzero there is a flag of nonzero weight. Write its interval minors as N_j on B_j, with size n_j and rank r_j, including the final interval N_p. The local product in Lemma 4.1 has, for j<p, the degree of the stable intersection
`Berg(N_j) ∩_stab Berg^{ell_j}(N_j),  ell_j=n_j−2r_j+1,`
and for j=p the signed omega invariant of N_p. The calculation of Lemma 4.1 works for disconnected loopless coloopless M too: its proof uses only the local restriction of the Chern roots to interval minors and colooplessness (to locate the removed first root on the last block). One can alternatively apply the proof below only to connected M and pass to disconnected M by multiplying component polynomials.

For a nonzero flag all ell_j≥0, and all these local intersections are nonzero. Put ell_p=n_p−2r_p; nonzero omega implies ell_p≥0. For X_j=A∩B_j, §1 implies
`d_j:=|X_j|−2rank_(N_j)(X_j) ≤ ell_j−1` for j<p if X_j is nonempty, and d_j=0≤ell_j if X_j is empty.

For the last interval, the [Fink–Shaw–Speyer top-coefficient overcrowding criterion, Corollary 10.13](https://arxiv.org/html/2411.19521v2#S10.SS3) gives d_p≤ell_p, with equality only if X_p is a union of components of N_p. To see the statement if N_p is disconnected, apply the connected criterion in each of its components. Each component has nonzero top coefficient (by multiplicativity and the rank degree bound), hence nonnegative size excess. An empty subset there contributes 0, the whole component contributes its size excess, and a proper nonempty subset has strictly smaller crowding than its component's size excess.

Now `rank_M(A) ≥ ∑_j rank_(N_j)(X_j)`: the chain A∩F_j has successive rank increments at least those obtained by contracting the whole preceding F_(j−1), by submodularity. Summing the local bounds proves
`|A|−2rank_M(A) ≤ ∑_j d_j ≤ ∑_j ell_j = n−2r+p−1 = c−i.`

If equality holds, all X_j for j<p must be empty, because otherwise the corresponding local bound would save one. Thus A is wholly in the last block; moreover rank_M(A)=rank_(N_p)(A), and A is a union of components of N_p. Write F=F_(p−1), so N_p=M/F and E−A contains F. Then
`rank_M(A)+rank_M(E−A) = rank_(M/F)(A)+rank_M(F)+rank_(M/F)((E−F)−A) = rank_M(E).`
So A is a union of components of M, proving the equality claim. The case p=1 is exactly the original top-coefficient obstruction. No nonnegativity assumption for g_i or for the signed flag weight is used.

For an independent disconnected proof, if g_i(M)≠0, at least one product of component coefficients with total degree i is nonzero. Apply the connected inequality to the subset of each component, including the whole component where the inequality follows from degree ≤ rank. Equality can occur only when each intersection is empty or the whole component.

*Details checked in the verification campaign.* (i) In §1, a level of a weight vector whose elements are spanned by higher levels consists of loops of $`\mathrm{gr}_z`$. So a cone of $`\mathrm{Berg}^{\ell}(N|X)`$ has at most $`r_N(X)+\ell`$ levels; this is its dimension, including the constant direction. (ii) Because the constant-term coefficient $`g_0`$ vanishes, every component in the last paragraph has degree $`i_k\ge1`$, so the connected theorem applies with $`1\le i_k\le\min(r_k,c_k)`$. For the empty and the whole component the bound reads $`0\le c_k-i_k`$ and $`c_k-r_k\le c_k-i_k`$. (iii) Dual invariance: $`r_{M^*}(E-A)=|E-A|-r+r_M(A)`$ gives $`\mathrm{crowd}_{M^*}(E-A)=\mathrm{crowd}_M(A)+r-c`$, and the threshold $`c^*-i=r-i`$ shifts by the same amount.

## Prior work and what is new (added in the verification campaign)

The case $`i=r`$ (the top coefficient $`\omega`$) is [FSS, Corollary 10.13](https://arxiv.org/html/2411.19521v2#S10.SS3), stated there for any matroid with $`n\ge2r`$. The flag formula used in §2 is [FSS, Theorem 3.8 and Lemma 4.1](https://arxiv.org/html/2411.19521v2#S4) (v2, March 2026; Lemma 4.1 is stated for connected $`M`$), which rests on Berget–Eur–Spink–Tseng, Theorem 10.12. The new content is the extension to every degree $`1\le i\le\min(r,c)`$, with the threshold $`c-i`$ and the union-of-components equality case, and the resulting degree bound. The method is a dimension count on coordinate projections of thickened Bergman fans. The arXiv searches recorded in the [report](../../../review/reports/p2k.md) found no earlier statement of the all-degree bound.

## Reproducibility (added in the verification campaign)

No computation is used by the proof. [`checks/verify-crowding-small.py`](../checks/verify-crowding-small.py) is **SANITY-ONLY**. On every loopless, coloopless matroid with at most 7 elements it checks that $`g_i=0`$ whenever the crowding certificate is present, for every $`1\le i\le\min(r,c)`$. It also checks the dual-invariance identity. The command, runtime and expected output are in [`checks/REPLAY.md`](../checks/REPLAY.md#verify-crowding-smallpy--p2k-crowding-and-size-excess-two).
