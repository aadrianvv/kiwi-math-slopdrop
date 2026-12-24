# The antepenultimate coefficient for every dense-cut matroid in the high-rank orientation

> **Verification campaign (2026-12):** proposed, not independently checked (group P2h, [report](../../../review/reports/p2h.md)). The theorem below covers unequal rank and corank ($`3\le c\le r`$). It is broader than the balanced theorem of [README.md](README.md), and like that theorem it is proposed only. I tested the final inequality and the local comparison numerically on random GF($`p`$) examples with $`n=10,11,12`$ and found no failures; see the report. The hypotheses cannot hold for $`n\le9`$, because they force $`c-q\ge3`$ with $`q\ge2`$.

**Theorem.** Give $`M`$ its orientation of rank $`r`$, corank $`c\le r`$, with $`c\ge3`$, and assume $`M`$ is 3-connected. If it has a proper nonempty subset of positive crowding, then $`g_{c-2}(M)\ge0`$. The proof uses the [nominal penultimate theorem](../proofs/penultimate.md) and published top-coefficient results.

If some proper subset has excess greater than one, the coefficient is already zero by the crowding bound. Otherwise choose a minimal dense set $`T`$, rank $`q`$, size $`2q+1`$, every proper subset having nonnegative deficit. This is a cyclic flat: deleting a restriction coloop or adding a closure point would increase its crowding, impossible for a proper subset; if its closure were the full ground it would span and its size would exceed the ground size in the high-rank orientation. More explicitly a spanning subset has size at most $`r+c\le2r`$. Thus the hypotheses for the dense-cut factorization of proper joins hold. In fact the proof permits any such $`T`$ with nonspanning deficits nonnegative.

Put $`i=c-2`$. Use $`A=A(T)=g_q((M|T)^+)`$ and $`A_x=A(T-x)`$, all rank-top local coefficients. By the [proper-join factorization](dense-word-lemmas.md#proper-join-factorization), the common proper-join factor $`K`$, independent of deletion, satisfies

```math
g_i(M)=AK+W_2,\qquad
g_i(M-x)=A_xK+W_{1,x},
```

where $`W`$ denotes signed spanning groups. We use [the local inequality](dense-word-lemmas.md#comparison-of-the-local-factors) $`4A\ge\sum_x A_x`$, and if every $`A_x=0`$ then $`A=0`$. It remains to compare and bound the spanning sums.

## 1. The averaged residual is nonnegative

Only spanning groups containing all exterior points, with exact ranks and boundary deficit zero or one, survive (see the [cut classifications and word counts](dense-word-lemmas.md#spanning-join-counts); one-omission groups vanish by the same 3-connectivity argument at any exterior rank). Write $`\mathcal S`$ and $`\mathcal G`$ for the saturated and deficit-one types. For a strict group $`G`$ define $`z_G=r-r(G)`$ and $`p_G=\bar g_{i-z_G}(M|G)`$. For $`F\in\mathcal S`$, define $`z_F,C_F,P_F,J_F`$ as in the [stable inner identity](inner-deletion.md). All signed restriction coefficients include the component factor. With $`B_z(h)=\binom{z+h-1}{h}`$, the original strict term is $`-B_z(2)p_G`$; its sum under deletions is four times that. An original saturated term is $`-B_z(2)C_F-zP_F`$ by the [saturated scan-position calculation](dense-word-lemmas.md#spanning-join-counts), since its top vanishes (if the boundary were a union of components with top nonzero, $`M`$ would disconnect across the whole exterior). In deletions outside its boundary it has weight $`-zC_F-P_F`$; in inside deletions it converts to a strict group with total weight $`-zJ_F`$. The converse matching is via taking closure in $`M`$; an added point in the deletion boundary could only come from such a zero-deficit old boundary, since nonspanning negative deficits are forbidden. Therefore the [inner identity](inner-deletion.md) gives

```math
4W_2-\sum_x W_{1,x}=\sum_{F\in\mathcal S}P_F. \qquad (1)
```

This last sum is nonnegative despite the component signs. If a saturated group $`F`$ has nonzero signed penultimate $`P_F`$, every component of $`M|F`$ meets its boundary $`S`$ (exact join ranks otherwise disconnect $`M`$), and each of their intersections has deficit zero (deficits add and are nonnegative). All except one component have nonzero top at their corank, by the degree bound and multiplicativity. For a component with nonzero top, crowding equality then forces the intersection to be the entire component, so it is a balanced atom inside $`T`$, and its top is 1. The remaining connected component $`F_0`$ contains the entire exterior and is a saturated spanning group; its penultimate is nonnegative by the [nominal penultimate theorem](../proofs/penultimate.md).

Group these $`F`$ by $`F_0`$. Let $`S_0=F_0\cap T`$, $`z_0=r-r(F_0)`$, and let $`U_j`$ be the atoms of $`T`$ disjoint from $`S_0`$. They are pairwise disjoint (otherwise two atoms cover $`T`$, incompatible with nonempty $`S_0`$). The cardinalities imply $`\sum_j r(U_j)\le z_0`$. Equality would make $`M-x`$, for the single point of $`T`$ outside $`S_0\cup\bigcup_jU_j`$, the direct sum $`M|F_0\oplus\bigoplus_j M|U_j`$: this uses exact rank increment from the modular pair $`F_0,T`$ and saturation of the disjoint union inside $`T`$ (a $`2q`$-point subset spans). This contradicts 3-connectivity of $`M`$, since $`z_0>0`$. Thus every atom subset has rank sum $`u<z_0`$. Its boundary union with $`S_0`$ is proper saturated by submodularity and nonspanning nonnegativity, and its closure gains no point. It gives the direct-sum group $`F_0\sqcup\bigcup_{j\in J}U_j`$; conversely all groups with this core arise once. Thus their signed sum $`P_F`$ is the connected core's penultimate times $`(1-1)^{\#\text{atoms}}`$, nonnegative. The same proof, with weight $`z_F=z_0-u`$, shows

```math
\sum_{F\in\mathcal S}z_F P_F\ge0 \qquad (2)
```

by the linear Boolean difference.

## 2. Express the remaining spanning weight in terms of strict cores

From the same scan formula,

```math
W_2=-\sum_{G\in\mathcal G}B_{z_G}(2)p_G
-\sum_{F\in\mathcal S} B_{z_F}(2) C_F
-\sum_{F\in\mathcal S} z_F P_F. \qquad (3)
```

We bound the first two sums together. By [the no-H recursion](inner-deletion.md),

```math
C_F=-\sum_{G\in\mathcal G,\,G<F}p_G-\sum_{H\in\mathcal S,\,H<F} C_H.
```

Substitute recursively in the first two sums of (3). For each strict $`G`$, its coefficient is $`-p_G`$ times

```math
\Psi(G)=B_{z_G}(2)+
\sum_{\varnothing\ne\mathcal C\,\text{chain of saturated }F>G}
(-1)^{|\mathcal C|} B_{z_{\max\mathcal C}}(2). \qquad (4)
```

A useful interpretation of (4): in $`N=M/G`$ the rank is $`z=z_G`$, size $`2z+2`$, and every nonspanning subset has deficit at least $`-1`$. This follows from exact ranks with $`T`$: for $`Y\subseteq T-(G\cap T)`$, its rank after $`G`$ is the rank increase from $`G\cap T`$ inside $`T`$; thus its deficit is $`d_T((G\cap T)\cup Y)-1`$. Any proper subset of $`N`$ also has deficit at least $`-1`$ if spanning, since its size is at most $`2z+1`$. A nonspanning deficit-minus-one subset is automatically a proper cyclic flat (a closure extra or coloop removal violates the deficit bound). The saturated joins $`F>G`$ correspond exactly to these nonspanning deficit-minus-one subsets of $`N`$. Distinct inclusion-minimal such subsets have union the entire ground: their intersection has deficit at least zero by minimality, and submodularity forces union deficit at most $`-2`$. Call them $`D`$. Each proper dense flat contains exactly one minimal $`D`$. At any rank cutoff the corresponding poset therefore has rooted pieces with least elements $`D`$ (if eligible), so its alternating chain sum including empty is 1 minus the number of eligible $`D`$. Evaluating (4) by top word placements with both H after the rank cutoff (equivalently marking a flat when the first H occurs after its rank-many diagonals) gives exactly

```math
\Psi(G)=B_z(2)-\sum_D B_{z-r_N(D)}(2). \qquad (5)
```

This is a finite arithmetic calculation of the chain sum, not a claim that $`\Psi`$ is itself an ordinary top coefficient of $`N`$.

## 3. Group strict terms by their connected exterior cores

A strict group $`G`$ of nonzero signed top has exactly one connected component $`G_0`$ containing all exterior points; all other components are atoms in $`T`$. Indeed all components meet its boundary, whose deficit one splits into one positive part and saturated parts. Nonzero top forces all saturated parts to be whole components, hence balanced strictly uncrowded atoms. The connected $`G_0`$ is itself a strict spanning group with nonnegative top. For a fixed core $`G_0`$, write $`S_0=G_0\cap T`$, $`z_0=r-r(G_0)`$, $`N_0=M/G_0`$ on $`T-S_0`$, and let $`U_1,\dots,U_m`$ be the atoms of $`T`$ disjoint from $`S_0`$, of ranks $`u_j`$. As before they are pairwise disjoint. Their total rank is at most $`z_0+1`$ by sizes. For any proposed subset $`J`$ of rank sum $`u_J<z_0`$, the union with the core has exact additive rank (nonspanning boundary of odd size and deficit bounded from below), hence is a direct sum of the core and its atoms. It is an actual strict group exactly when the union is flat. If closure adds a point, it gains exactly one (boundary becomes saturated; more would violate the nonspanning bound). Equivalently $`U_J=\bigcup_{j\in J}U_j`$ is nonspanning saturated in $`N_0`$, and it is an actual strict group iff $`U_J`$ is flat. Every actual group with that core has signed top equal to $`(-1)^{|J|}`$ times the core top.

We claim that summing (5) with these signs gives a nonnegative multiplier of the core top. Here are the details.

First suppose no single $`U_j`$ is the whole ground of $`N_0`$. Each $`U_j`$ retains its original matroid in $`N_0`$: if $`u_j<z_0`$, rank additivity with $`S_0`$ follows as above; if $`u_j=z_0`$, a set of size $`2q-1`$ inside $`T`$ spans, so rank additivity still holds. Each $`U_j`$ is a strictly uncrowded balanced atom on its own ground. For any minimal dense $`D`$ in $`N_0`$, each $`U_j`$ is either contained in $`D`$, disjoint from $`D`$, or overlaps it with union the whole ground. Indeed a proper nonempty intersection inside $`U_j`$ has positive deficit; submodularity then forces the union deficit at most $`-2`$, possible only at the whole ground. In particular $`D`$ cannot be contained in $`U_j`$.

For a valid group $`G=G_0\cup U_J`$, dense flats in $`M/G=N_0/U_J`$ correspond to dense flats in $`N_0`$ containing $`U_J`$ (the removed $`U_J`$ has deficit zero). Above a particular original minimal $`D`$, the smallest possible such flat is $`D`$ plus the selected atoms disjoint from it; selected atoms contained in $`D`$ change nothing. If an overlapping atom covering the ground is selected there is no proper flat. Otherwise the displayed union is a proper dense flat when its additive rank is below $`z_0`$: rank additivity follows from the $`-1`$ deficit bound, and closure can add no point. If its additive rank is at least $`z_0`$, it spans by its cardinality. Thus (5) is

```math
B_{z_0-u_J}(2)
-\sum_D B_{z_D-u_{J,D}}(2),\qquad z_D=z_0-r(D), \qquad (6)
```

where $`u_{J,D}`$ sums ranks of selected atoms disjoint from $`D`$; omit the term if a selected overlapping ground-covering atom occurs. Interpret any nonexistent rank-zero gap term as zero. Here the offsets for disjoint atoms cannot sum above $`z_D`$ because their sizes are even and the complement of $`D`$ has size $`2z_D+1`$.

Formula (6) extends by zero to invalid groups. If $`u_J\ge z_0`$, $`U_J`$ spans by cardinality and all these terms are zero, with the formal quadratic giving zero also at gap $`-1`$. If $`U_J`$ is nonspanning but not flat, its closure adds exactly one point and contains a unique minimal dense $`D_0`$. There is no dense original minimal $`D`$ contained in the disjoint sum $`U_J`$, since it has no negatively deficient subset. Thus $`D_0`$ contains the new point and $`D_0\cup U_J=\mathrm{cl}(U_J)`$, giving exactly the same binomial as the base term in (6). Any other $`D`$ joins that closure to the whole ground and gives zero. This proves cancellation for invalid groups.

Now sum (6) over **all** $`J`$ with signs $`(-1)^{|J|}`$. The base is the ordinary quadratic finite difference of $`B_{z_0}(2)`$ in increments $`u_j`$. A $`D`$ containing any atom contributes zero, because inclusion of that atom does not change its term. A remaining $`D`$ contributes the quadratic difference over atoms disjoint from it only: the overlapping ground-covering atoms are forced not to be selected.

This total subtraction never exceeds the base. For no atoms, this is just $`\sum_D B_{z_D}(2)\le B_{z_0}(2)`$, since distinct dense atoms have disjoint complements of sizes $`2z_D+1`$. For one atom of rank $`u`$, if a remaining $`D`$ is disjoint from it, it is the only remaining one: another disjoint $`D`$ would also have complement containing the same atom, and another overlapping covering $`D`$ would have complement inside that atom. Both contradict disjointness of complements. Its difference $`B_{z_D}(2)-B_{z_D-u}(2)`$ is at most the base $`B_{z_0}(2)-B_{z_0-u}(2)`$. If instead all remaining $`D`$'s cover the ground together with the overlapping atom, their disjoint complements lie inside the atom, so their binomial sum is at most $`B_u(2)`$, which the base dominates by superadditivity. For two or more atoms, a remaining $`D`$ cannot overlap one with union the ground, because all other atoms would then be contained in $`D`$. It must be disjoint from all, and is unique if present. Its finite difference is of order $`m`$, exactly the base (product of increments when $`m=2`$, zero for $`m\ge3`$). Finally, if a single $`U_j`$ is all of $`N_0`$ (its rank in $`T`$ is $`z_0+1`$), it cannot be selected in a genuine group and there are no other atoms. Then the multiplier is just $`\Psi(G_0)\ge0`$ by the same complement bound as in the no-atom case.

This proves that every connected core's multiplier is nonnegative. Hence the first two sums of (3) together are nonpositive. By (2) also the last sum is nonpositive, proving $`W_2\le0`$.

## 4. Conclusion and balanced case

Equation (1) and the nonnegative signed penultimate sum of §1 give $`\sum_x W_{1,x}\le4W_2\le0`$. The smaller matroids have nonnegative penultimate coefficients, so if $`\sum_x A_x>0`$ we get $`K\ge0`$. Then

```math
4g_i(M)-\sum_{x\in T} g_i(M-x)
=(4A-\sum_x A_x)K+\sum_{F\in\mathcal S}P_F\ \ge0 .
```

If all $`A_x=0`$, then $`A=0`$ and the same identity proves the sign. This proves the theorem.

For **balanced** matroids, if there is no positive-crowding proper subset, matroid union gives two disjoint bases and the [balanced two-bases proof](two-bases.md) applies. If there is a positive-crowding subset, use this theorem after the connectivity reductions: direct sums and 2-sums of balanced factors have only smaller balanced antepenultimate coefficients and known penultimates/tops; if factors of a balanced split have nonzero imbalances, the total possible degree drops by at least one, so only known penultimates and tops are needed. Loops and coloops give zero. This covers the balanced case, not the unrestricted problem at unequal rank and corank.
