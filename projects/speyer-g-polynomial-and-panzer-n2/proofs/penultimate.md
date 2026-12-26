# Nonnegativity of the nominal penultimate coefficient

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/p2b.md)

**Lean 4 (✅ full ranked closure):** [`speyer_penultimate_nonnegative`](../../../formalization/KiwiLean/SpeyerP2bFull.lean)
checks the full statement below for the actual g-polynomial, including the signed-sum cancellation and a local proof of the top-coefficient input. The [strict 565-module cold replay](../../../formalization/P2B-SCOPE.md) passed with 826 reports using only `propext`, `Classical.choice`, and `Quot.sound`; no external certificate or structural interface remains as a premise.

**Theorem.** For a matroid $`M`$, let $`d=\min(\mathrm{rk}\,M,\mathrm{corank}\,M)`$. If $`d\ge2`$, then $`[t^{d-1}]g_M(t)\ge0`$. Here “penultimate” refers to the nominal bound $`d`$, not to the actual degree of the polynomial. This does not claim nonnegativity in other degrees.

The argument below gives the complete allocation, with full proofs of the geometric and grouping inputs in the linked companion manuscripts. See [the verification record](../VERIFICATION.md) for what the audit checked.

## Statement

Let $`M`$ be a matroid on a finite set $`E`$ with $`n=|E|`$, rank $`r`$ and corank $`n-r`$, let $`g_M(t)`$ be Speyer's $`g`$-polynomial (normalised as in Fink–Shaw–Speyer §1; see the [quadratic proof](quadratic.md#setup-and-notation), facts (G1)–(G6)), and $`g_i(M)=[t^i]g_M(t)`$. Put $`d=\min(r,n-r)`$, so that $`\deg g_M\le d`$. **If $`d\ge2`$ then $`g_{d-1}(M)\ge0`$.** The top coefficient $`g_d(M)`$ (which is $`\omega(M)`$ or $`\omega(M^*)`$) is known to be nonnegative and is an input, not a claim; $`g_{d-1}`$ is the coefficient one below the nominal top, which may be the actual top coefficient (or zero) when $`g_d(M)=0`$. This is the coefficient $`t^{d-1}`$ of [Speyer's conjecture](https://arxiv.org/abs/math/0603551) (Conjecture 1.2 of [Fink–Shaw–Speyer](https://arxiv.org/html/2411.19521v2)).

## Setup and notation

* $`r_M`$ is the rank function; $`M|X`$ and $`M/X`$ are restriction and contraction; a *flat* is a closed set. $`c(N)`$ or $`b(N)`$ is the number of connected components of $`N`$. For a connected component $`C`$ of a minor, its *size excess* is $`|C|-2\,\mathrm{rk}(C)`$ (corank minus rank); it is *balanced* if this is zero.
* $`\delta(X)=2r_M(X)-|X|`$ is the *deficit*; the *crowding* of FSS §10 is $`|X|-2r_M(X)=-\delta(X)`$.
* $`\omega(N)=g_{\mathrm{rk}N}(N)`$ is the top coefficient; $`\omega(N)=0`$ unless $`|E(N)|\ge 2\,\mathrm{rk}N`$. $`\omega^\circ(N)=(-1)^{b(N)-1}\omega(N)`$ is its signed version.
* $`N^+`$ is the *rank-preserving free extension* of $`N`$ by a new element $`p`$: $`p\in\mathrm{cl}(X)`$ if and only if $`X`$ spans $`N`$. $`A(N)=\omega(N^+)`$.
* For two disjoint bases $`I_1,I_2`$ of $`M`$, $`R=E\setminus(I_1\cup I_2)`$ and $`w(X)=\delta(X)+|R\cap X|`$.
* $`D(N)=D(N,N)`$ is the diagonal Dilworth truncation of Berget–Fink, whose *expected rank* is $`2\,\mathrm{rk}N-1`$.
* Full-loss cuts, tight sets, the indicators $`x_L,x_L^a`$, the weight $`\eta_L`$ and *receivers* are defined in §§1–2 where they first occur; the single-element specialization subdivision and its *interior zero-interface cells* are defined in [inputs/specialization.md](../inputs/specialization.md).

**Imported results.**

* (I1) $`\omega(N)\ge0`$ for every matroid $`N`$ ([Berget–Fink, arXiv:2412.11759, Theorem E](https://arxiv.org/html/2412.11759v2); [Eur–Fink–Larson, arXiv:2510.05207v2, Corollary 1.2](https://arxiv.org/abs/2510.05207)). With $`g_{M^*}=g_M`$ this gives $`g_d(M)\ge0`$.
* (I2) [FSS Corollary 10.13](https://arxiv.org/html/2411.19521v2#S10.SS3): if some $`X\subseteq E(N)`$ has crowding $`>|E(N)|-2\,\mathrm{rk}N`$, or crowding equal to it without being a union of components, then $`\omega(N)=0`$.
* (I3) [FSS Theorem 3.8 and Lemma 4.1 (v2)](https://arxiv.org/html/2411.19521v2#S4): the flag-weight formula for $`e_{i-1}(y'_M)\ast\mathrm{Berg}(M)`$ on the cone of a flag of flats, including the corrected v2 sign $`(-1)^{c(M_p)-1}`$ on the terminal factor. This is the source of the signs $`\omega^\circ`$ below.
* (I4) [Berget–Fink, Corollary 6.16](https://arxiv.org/html/2412.11759v2#S6.SS2): the paired top intersection counts bases of the Dilworth truncation by external activity, and vanishes unless the truncation has its expected rank. Used for $`A(M|F)>0\Rightarrow D(M|F)`$ has rank $`2r(F)-1`$.
* (I5) [FSS Proposition 12.1](https://arxiv.org/html/2411.19521v2#S12.SS1) (if $`|E(N)|=2\,\mathrm{rk}N`$ then $`\omega(N)\in\{0,1\}`$, and $`\omega(N)=1`$ exactly when every component is balanced with no proper nonempty crowded subset) and the crowded-chain sums of FSS Propositions 10.4–10.5; used in the Möbius computation of the grouping lemma.
* (I6) The base-packing form of the matroid union theorem (Edmonds 1965): $`M`$ has two disjoint bases if and only if $`|E\setminus X|\ge2(r-r_M(X))`$ for all $`X\subseteq E`$.
* (I7) The [all-degree crowding bound](crowding.md) (entry P2k of this packet) at $`i=r-1`$, and the packet inputs [ray formula and full-loss cut](../inputs/ray-and-full-loss-cut.md), [positive-excess grouping](../inputs/positive-excess-grouping.md), [specialization](../inputs/specialization.md), [receiver lifting](../inputs/receiver-lifting.md) and [Boolean lifted cells](../inputs/boolean-lifted-cells.md).

## 1. Signed rays and their grouping

By duality suppose $`M`$ has rank $`r`$ and corank $`r+u`$, $`u\ge0`$. Assume $`M`$ connected for now. Put

```math
\delta(X)=2r_M(X)-|X|,\qquad
A(N)=\omega(N^+),\qquad \omega(N)=[t^{r(N)}]g_N(t),
```

where $`N^+`$ is rank-preserving free extension. We use top-coefficient nonnegativity $`\omega\ge0`$ from [Berget–Fink, Theorem E](https://arxiv.org/html/2412.11759v2) (reproved in [Eur–Fink–Larson, arXiv:2510.05207v2, Corollary 1.2](https://arxiv.org/abs/2510.05207)), and the [crowding criterion of Fink–Shaw–Speyer, Corollary 10.13](https://arxiv.org/html/2411.19521v2#S10.SS3): if a connected matroid $`C`$ has $`\omega(C)>0`$, every proper nonempty subset has strictly greater deficit than $`C`$.

If $`M`$ has no two disjoint bases, the matroid union criterion (I6) gives $`X`$ with $`|E\setminus X|\le 2r-2r_M(X)-1`$, i.e. of crowding $`|X|-2r_M(X)\ge n-2r+1=u+1`$. It is proper and nonempty, since $`E`$ has crowding $`u`$ and $`\varnothing`$ has crowding $`0`$. The [crowding bound](crowding.md) (all-degree extension of FSS Corollary 10.13, applied with $`i=r-1`$; a separate entry of this packet) gives $`g_{r-1}=0`$, including equality at the threshold for connected $`M`$. Otherwise fix two disjoint bases $`I_1,I_2`$, and put $`R=E\setminus(I_1\cup I_2)`$. The sum of their rank deficits is

```math
w(X)=2r_M(X)-|I_1\cap X|-|I_2\cap X|=\delta(X)+|R\cap X|\ge0.
```

For any basis $`I`$ the [one-ray formula](../inputs/ray-and-full-loss-cut.md#1-the-signed-ray-formula) reads $`g_{r-1}(M)=\sum_F\big(r_M(F)-|I\cap F|\big)A(M|F)\,\omega^\circ(M/F)`$, the sum over nonempty proper flats. Adding the formulas for $`I_1`$ and $`I_2`$, and using $`|I_1\cap F|+|I_2\cap F|=|F|-|R\cap F|`$, gives

```math
2g_{r-1}(M)=\sum_{\varnothing\ne F\subsetneq E\text{ flat}}
w(F)A(M|F)\omega^\circ(M/F),\qquad
\omega^\circ(N)=(-1)^{b(N)-1}\omega(N)
```

for a nonempty terminal matroid with $`b(N)`$ connected components. The formula uses the degree-one stable intersection of the Fink–Shaw–Speyer signed fan with the convex maximum basis-weight function; along a translated $`F`$-ray its slope changes from $`|I_j\cap F|`$ to $`r(F)`$.

Here is the [grouping lemma and its full proof](../inputs/positive-excess-grouping.md). For a nonzero ray contribution, discard its balanced (zero-excess) terminal components. Let $`C_1,\ldots,C_s`$ be the remaining terminal components, all of positive size excess and positive top coefficient. Define $`P=\bigcup_j C_j`$, $`L=E\setminus P`$. The $`C_j`$ occur unchanged in $`M/L`$. Groups with $`s=0`$ have weight zero, since their base deficit is $`-u`$. A group with $`s\ge1`$ and $`A(M|L)>0`$ contributes

```math
(-1)^{s-1} A(M|L)\,\prod_j\omega(C_j)\,\eta_L. \qquad (1)
```

To specify $`\eta_L`$, use the cut of full rank loss against $`P`$:

```math
r_M(X)-r_{M/P}(X)=r_M(L)-r_{M/P}(L),\qquad X\subseteq L.
```

A set in this cut has $`M/X`$ split as the direct sum of the restriction to $`P`$, unchanged from $`M/L`$, and $`(M|L)/X`$. This follows by adding the two ranks in $`M/X`$, and using that a strong quotient of equal total rank is an identity. A tight set means a nonempty $`X\subseteq L`$ with $`\delta(X)=\delta(L)`$. Let $`x_L`$ be the indicator that there is no proper tight set in this cut. For $`a\in L`$, let $`x_L^a`$ be the indicator that there is no proper tight set in this cut containing $`a`$, and set $`x_L^a=0`$ for $`a\notin L`$. Then

```math
\eta_L=\delta(L)x_L+\sum_{a\in R}x_L^a .
```

This is nonnegative: if $`x_L=1`$, it is $`w(L)`$, otherwise it is a sum of indicators. The grouping lemma proves (1) by the Möbius sum on the lattice of balanced saturated sets. It also shows that $`\delta(L)\le1`$ and $`\delta(X)\ge\delta(L)`$ for every nonempty $`X\subseteq L`$. The latter inequality follows from the expected rank $`2r(L)-1`$ of the diagonal Dilworth truncation whenever $`A(M|L)>0`$.

## 2. Receivers and persistent occupation

For any $`j`$ in (1), put $`B=C_j`$, $`H=E\setminus B`$, and $`N=M|H`$. Call $`H`$ a receiver, with its one-component group indexed by $`B`$. The flat $`L`$ belongs to the full-loss cut on $`H`$ against $`B`$. Form the rank-preserving extension of $`N`$ by a mark $`p`$ having exactly this cut. It exists: the Higgs lift of $`M/B`$ toward $`N`$, one rank below $`N`$, is its contraction at $`p`$; the lift has rank function $`\min(r_N,r_{M/B}+r_N(H)-r_{M/B}(H)-1)`$. See [the full-loss specialization construction](../inputs/ray-and-full-loss-cut.md#2-the-full-loss-cut).

If the local restriction has rank one, the full-loss cut on it contains only its whole ground among the nonempty flats; the local specialization is the free extension itself, with one interior cell. In higher local rank use the same subdivision proof without a separate convention.

By the [specialization subdivision](../inputs/specialization.md), $`A(M|L)`$ is a sum of the nonnegative top weights of its interior zero-interface cells for this cut restricted to $`L`$. The [receiver-lifting lemma](../inputs/receiver-lifting.md) appends the $`C_i`$ for $`i\ne j`$, unchanged, to each such cell and gives an interior zero-interface cell of $`N^+`$, multiplying its top weight by $`\prod_{i\ne j}\omega(C_i)`$. To recall the interiority test, split a union of exterior components into $`J`$, the portion in the old local cell, and $`C`$, the appended portion. For $`J\ne\varnothing`$, the rank in $`N`$ of $`J\cup C`$ is at least $`r_N(J)+r_{N/L}(C)`$, and $`r_N(J)`$ strictly exceeds its rank in the old cell. For $`J=\varnothing`$ and $`C\ne\varnothing`$, equality $`r_N(C)=r_{N/L}(C)`$ would disconnect $`M`$, as $`C`$ is a union of components of $`M/L`$. Unions containing the marked factor satisfy strict rank by freeness in the ambient polytope. The lifted face is realized by adding the active equality at $`L`$ to the old face. In particular $`A(N)>0`$.

The occupation indicators satisfy

```math
x_H=x_L,\qquad x_H^a=x_L^a \quad(a\in L\cap R). \qquad (2)
```

In addition, if $`x_L=0`$, then $`x_H^a=0`$ for each $`a\in(H\setminus L)\cap R`$, so $`\eta_H=\eta_L`$ in this case.

For the forward exclusion, a proper tight $`X\subsetneq L`$ in the group cut extends to $`X\cup(H\setminus L)`$, which is proper, tight in $`H`$, and in the receiver cut. This is rank additivity from the splitting of $`M/X`$. This extension contains every mark outside $`L`$, proving the extra assertion.

For the converse, let $`G\subsetneq H`$ be proper tight in the receiver cut, and write $`a=\delta(L)\le1,\ b=\delta(H)`$. If $`L\cap G\ne\varnothing`$, the lower deficit bounds on $`L,H`$ give $`\delta(L\cap G)\ge a`$ and $`\delta(L\cup G)\ge b`$. Submodularity forces equality in both and modularity. If $`L\cap G=\varnothing`$, then $`a<0`$ contradicts these bounds and submodularity; $`a=0`$ forces modularity; and $`a=1`$ forces $`\delta(L\cup G)=b+1`$ by parity, also giving modularity. In the disjoint modular case the intersection is in the receiving cut, which is impossible: $`\varnothing`$ has zero rank loss, whereas connectedness across $`H,B`$ gives positive full loss. Here closure under modular intersections follows by rank submodularity in the quotient and maximality of the loss.

Now $`L\cup G=H`$. To see this, the portion $`(L\cup G)\setminus L`$ in $`N/L`$ has the same deficit $`b-a`$ as its whole ground. Each component of $`N/L`$ has positive size excess and positive top coefficient, so its whole ground strictly minimizes its deficit (also compared with its empty subset). The only minimizing subset of the direct sum is therefore its whole ground. Thus $`J=L\cap G`$ is proper in $`L`$. Modularity gives $`N/J=(M|L)/J\oplus N/L`$, and $`J`$ remains in the receiving cut since $`L`$ and $`G`$ are a modular pair in that cut. Consequently all the $`C_i`$ are unchanged separate factors in $`M/J`$. This puts $`J`$ in the group cut of $`L`$, and $`J`$ is tight and contains every marked point of $`L\cap G`$. This proves (2).

## 3. Allocation and Boolean cancellation

For a group (1), distribute its weight $`\eta_L`$ over its $`s`$ receivers as follows.

* If $`x_L=1`$, give $`H_j=E\setminus C_j`$ weight $`w(H_j)`$. These add to $`w(L)=\eta_L`$: for either $`I=I_1`$ or $`I_2`$,

```math
r(H_j)-|I\cap H_j|=|I\cap C_j|-r_{M/L}(C_j).
```

Summing uses the rank-additive partition of $`M/L`$, and gives $`r(L)-|I\cap L|`$.
* If $`x_L=0`$, give each receiver $`\eta_L/s`$. By (2) this is $`\eta_H/s`$ at that receiver.

For each allocation to $`H`$, expand $`A(M|L)`$ in the local zero-interface cells, then lift. At a fixed receiving cell, an incoming group is specified by the set $`T`$ of exterior components of positive excess that it appends; $`T=\varnothing`$ denotes the receiver group itself. The [Boolean cell lemma, including its proof and the reverse local-cell correspondence](../inputs/boolean-lifted-cells.md), says that all possibilities are exactly the subsets of one maximal set $`T_{\max}`$. The reason is that an appended set can shrink by absorbing any component into the active base flat. To unite two appended sets, intersect their active base flats; their pair is modular and the intersection remains active. Rank submodularity then shows the common removed components already split independently of both within the intersection quotient, and both sets of distinct removed components split as well. The resulting union is appendable. For fixed $`T`$, restricting the cell to the new base flat recovers the local cell uniquely, and the lifted top weight is the same at this receiver for every such occurrence.

Write $`q=|T_{\max}|`$. The common multiplier outside the alternating sum is $`\omega(M/H)`$ times the lifted top weight, which is nonnegative. By (2) all incoming groups are of the receiver's type, and they have $`s=|T|+1`$. Thus the remaining sum at the cell equals

```math
\begin{cases}
w(H)\displaystyle\sum_{T\subseteq T_{\max}}(-1)^{|T|},& x_H=1,\\
\eta_H\displaystyle\sum_{T\subseteq T_{\max}}\frac{(-1)^{|T|}}{|T|+1},&x_H=0.
\end{cases}
```

The first case is $`w(H)`$ for $`q=0`$ and zero otherwise. The second is $`\eta_H\int_0^1(1-z)^q\,dz=\eta_H/(q+1)`$. Both are nonnegative. Summing over receiving cells and receivers proves the connected claim.

## 4. General matroids

Loops and coloops give zero. In a direct sum of the remaining components, let $`d_i`$ be the smaller of the component's rank and corank. Their sum is at most $`d`$. If it is less than $`d-1`$, the target coefficient is zero. If it equals $`d-1`$, that coefficient is a product of the nominal top coefficients. If it equals $`d`$, the coefficient is a sum of products with one penultimate factor, all others nominal top. A rank-one or corank-one component contributes zero constant term instead of a penultimate factor. All contributions are nonnegative. This finishes the argument.

## Prior work and what is new

* **Not new (inputs).** $`\omega\ge0`$ is Berget–Fink Theorem E (arXiv:2412.11759; reproved by Eur–Fink–Larson, arXiv:2510.05207v2, Corollary 1.2). The flag-weight formula is Fink–Shaw–Speyer (arXiv:2411.19521v2) Theorem 3.8 with Lemma 4.1 (the v2 version, which corrects a sign of v1), resting on Berget–Eur–Spink–Tseng Theorem 10.12. The crowding vanishing criterion is FSS Corollary 10.13 and its $`|E|=2\,\mathrm{rk}`$ case FSS Proposition 12.1. The Dilworth-truncation/external-activity count is Berget–Fink Corollary 6.16. Base packing is Edmonds' matroid union theorem. Higgs lifts and modular cuts are classical. $`g_1=\beta`$ (Speyer 2009, Theorem 5.1) covers $`d=2`$.
* **Known special cases of the conclusion.** All coefficients are known to be nonnegative for matroids realizable over $`\mathbb C`$ (Speyer 2009); for $`d\le3`$ (from $`g_1=\beta`$, $`g_2=\beta+\omega-1`$ for connected rank-three matroids, and $`\omega\ge0`$; see e.g. M. Larson's 2026 lecture notes on K-theoretic positivity, Corollary 5.39); for sparse paving (Ferroni–Schröter, arXiv:2208.04893, Theorem 9.21), split (Gao–Xie, arXiv:2609.35550, Theorem 1.1) and paving matroids (Wang, arXiv:2609.30597); and, via FSS v2 Theorem 1.5 with $`\omega\ge0`$, when every proper-flat contraction is connected.
* **What this writeup adds.** A signed two-ray formula for $`2g_{r-1}`$, its regrouping by positive-excess terminal components with an exact Möbius cancellation of balanced components, and an allocation to receivers whose lifted specialization cells carry a Boolean sender family. Together these prove $`g_{d-1}\ge0`$ for **every** matroid with $`d\ge2`$. A literature search (December 2026; see the review report) found no earlier statement of this for all matroids with $`d\ge4`$.

## Reproducibility

The proof uses no computation. The script [`checks/verify-quadratic-penultimate-small.py`](../checks/verify-quadratic-penultimate-small.py) is **SANITY-ONLY**. On all matroids with at most 7 elements it checks $`g_{d-1}\ge0`$. For connected $`M`$ with $`2\le r\le n-r`$ it also checks the identity $`A(N)=\omega(N^+)`$, the one-ray formula, the crowding zero, the grouping formula (1), the deficit bounds, constancy of $`A`$ on tight sets, the occupation transfer (2), and nonnegativity of the receiver totals of §3. It does not simulate the specialization cells or the Boolean sender sets. Replay instructions and the expected output are in [`checks/REPLAY.md`](../checks/REPLAY.md).
