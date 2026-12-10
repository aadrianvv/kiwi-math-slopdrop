# The top Speyer coefficient when the ground set has $`2r+2`$ elements

> **Verification campaign (2026-12):** VERIFIED (second part of entry P2k) — [report](../../../review/reports/p2k.md)

*Notation (added in the verification campaign).* $`\omega(M)=g_r(M)`$ is the top coefficient of Speyer's $`g`$-polynomial in the normalization of [Fink–Shaw–Speyer (FSS), arXiv:2411.19521v2](https://arxiv.org/abs/2411.19521). The crowding of $`F\subseteq E`$ is $`\sigma(F)=|F|-2r_M(F)`$. The diagonal Dilworth truncation $`D=D(M,M)`$ is the matroid on $`E`$ whose independent sets are the $`X`$ with $`|Y|\le2r_M(Y)-1`$ for every nonempty $`Y\subseteq X`$ (Berget–Fink); its rank is at most $`2r-1`$. A *crowding record* is a set with no subset of larger crowding and no subset of equal crowding that fails to be a union of components of its restriction (FSS §10). The *point* $`P`$ of $`L=D^*`$ means the full parallel class, $`w_P=|P|`$, $`w_\ell=|\ell|`$ for a line (rank-two flat) $`\ell`$, and $`d_P`$ is the number of lines containing $`P`$. The computation below uses the chain formula of FSS Theorem 10.16 restricted to crowding records.

This is an all-rank formula at fixed size excess two, extending the excess-zero and excess-one cases worked out by [Fink–Shaw–Speyer, sections 12.1–12.2](https://arxiv.org/html/2411.19521v2). It is about the rank-degree coefficient $`\omega`$, not the unrestricted cubic.

**Theorem.** Let $`M`$ be connected of rank $`r`$ on $`n=2r+2`$ elements. Write $`D=D(M,M)`$ for the diagonal Dilworth truncation. If $`D`$ is not connected of rank $`2r-1`$, then $`\omega(M)=0`$. Otherwise let $`L=D^*`$, of rank three, and regard the rank-one parallel classes of $`L`$ as points of its simplification. For a point $`P`$, let $`d_P`$ be the number of lines through $`P`$. Then

```math
\boxed{\quad \omega(M)=\frac18\sum_{P:\ d_P\ge3}(d_P-1).\quad}
```

In particular, at this size the expected-rank connectedness condition on $`D`$ is both necessary and sufficient for strict positivity, and the value depends only on the incidence structure of the simplification of $`D^*`$, not its parallel-class sizes.

## Setup and path counts

The deficient-rank and disconnected-$`D`$ vanishing tests are due to [Berget–Fink, Lemma 7.6](https://arxiv.org/html/2412.11759) and [Larson, Proposition 9.46](https://mattlarson2399.github.io/Papers/Kpositivity.pdf#page=79), respectively. For the disconnected test it also suffices to read the proof of Berget–Fink Lemma 7.6: the join product on the connected components of the Dilworth truncation bounds the second exponent strictly below $`n-r`$, using connectedness of $`M`$. This part of their proof uses disconnectedness itself, irrespective of how it was inferred. Hence assume $`D`$ is expected-rank and connected. There is then no proper subset of crowding $`\sigma(F)=|F|-2r_M(F)`$ at least two: for such an $`F`$, the partition into $`F`$ and the other singletons violates the strict Dilworth partition inequality, or equivalently $`F`$ is overcrowded. Minimal nonempty crowded subsets are precisely the circuits of $`D`$, by the Dilworth independence criterion, and have crowding zero. Thus every circuit of $`D`$ is even.

We use the set version of [Fink–Shaw–Speyer, Theorem 10.16](https://arxiv.org/html/2411.19521v2). A crowding record has no subset of greater crowding, and a subset of equal crowding must be a union of components of the restriction. The chains contributing here start at a record $`H`$ of crowding zero (possibly empty), may contain one record $`F`$ of crowding one, and end at $`E`$. In the two-step case $`H`$ must contain $`Z(F)`$, the union of the crowding-zero components of $`M|F`$. The signs are $`(-1)^{c(H)}`$ without the middle record and $`(-1)^{c(H)+1}`$ with it.

The Ferroni paths have $`r-1`$ diagonals and two horizontal steps. For a record $`H`$ of crowding zero and rank $`h`$, a path above its point must take its first horizontal step after at least $`h`$ diagonals. The number is $`\binom{r-h+1}{2}`$. If we also require the path to lie above the crowding-one point of a record $`F`$ of rank $`f`$, then the second horizontal step must be after at least $`f`$ diagonals. Thus the number is

```math
P(h,f)=\sum_{j=f}^{r-1}(j-h+1)=(r-f)(f-h+1)+\binom{r-f}{2}.
```

In particular it is linear in $`h`$ for fixed $`F`$.

## The zero records

Every crowding-zero record is a disjoint union of minimal crowded subsets, which are exactly $`D`$-circuits. Indeed each of its components has nonnegative crowding and hence crowding zero; a proper crowded subset in one component would violate the record condition. Conversely a disjoint union of $`D`$-circuits that is a proper subset of $`E`$ is rank-additive in $`M`$, since a rank loss would give crowding at least two. Thus it is a record. In the rank-three dual $`L`$, the circuits of $`D`$ are the complements of lines. All line weights $`w_\ell=|\ell|`$ are even, since $`n`$ and all circuits of $`D`$ are even.

Two $`D`$-circuits are disjoint precisely when their two complementary lines cover $`E`$. If the two lines are disjoint their circuit union is $`E`$, not a zero record. Otherwise the intersection is a point $`P`$ (its full parallel class), and $`d_P=2`$. Conversely every point of line degree two occurs this way, as its two lines cover $`E`$. There cannot be three pairwise disjoint circuits when $`L`$ is connected: three lines whose pairwise unions cover $`E`$ force every point to be in at least two of the lines, leaving at most three points in the simplification. Rank three would then force $`L`$ to be a direct sum of three parallel classes, contrary to connectivity.

Consequently the zero records contribute

```math
\binom{r+1}{2}
-\sum_{\ell}\binom{w_\ell/2}{2}
+\sum_{P:\ d_P=2}\binom{w_P/2}{2},
\qquad w_P=|P|.
```

For $`d_P=2`$, the point weight $`w_P`$ is even, by inclusion–exclusion on its two even-weight lines.

## The crowding-one records and their cancellation

A crowding-one record $`F`$ has one connected component $`Q`$ of crowding one, with all other components of crowding zero. The component $`Q`$ is itself a record and has no proper subset of positive crowding. If $`D(M|Q)`$ is disconnected, its minimal crowded sets are pairwise disjoint and there are at least two of them: [Fink–Shaw–Speyer, Lemmas 12.3–12.4](https://arxiv.org/html/2411.19521v2) give the disjoint case or the case in which every pair of circuits covers $`Q`$, with the latter case implying connected $`D(M|Q)`$. In the disjoint case the zero records within $`Q`$ are all unions of these circuits. This follows either from their Proposition 12.6 or by applying the zero-record argument above (every such union is even, hence proper in the odd-sized $`Q`$). Adding the required $`Z(F)`$ gives the eligible $`H`$'s; the $`H`$-part of the sign alternates with the selected circuits. The alternating sum of the linear expression $`P(h,f)`$ over subsets of at least two selectable circuits is zero. Thus these $`F`$'s cancel completely.

Suppose instead $`D|Q`$ is connected. Its rank is $`2r_M(Q)-1`$, since a minimizing Dilworth partition with more than one part would give a direct sum. Its nullity is therefore two. By duality $`(D|Q)^*=L/(E-Q)`$ has rank two, so $`E-Q`$ has rank one in $`L`$; connectivity of the contraction forces $`E-Q=P`$ to be an entire parallel class, or else a loop would remain. The contraction is connected exactly when $`d_P\ge3`$, since it then has at least three parallel classes, one for each line through $`P`$. Conversely for each such $`P`$, $`Q=E-P`$ is connected in $`D`$ and $`M`$ and has crowding one. It has no proper subset of positive crowding, since that subset would have Dilworth nullity at least two and hence the same nullity as $`D|Q`$, making its complement coloops. Thus $`Q`$ is indeed a record. No extra zero components can be adjoined to this $`Q`$: $`P`$ contains no $`D`$-circuit, since $`E-P`$ spans $`L`$ by connectedness of $`L`$.

For this $`F=Q`$, the zero records $`H`$ are empty and the complements of lines through $`P`$; no two of those complements are disjoint, since no two of the lines cover $`E`$ when $`d_P\ge3`$. Write $`w_P=2a+1`$, odd because $`Q`$ has crowding one. Then $`f=r-a`$, and for a line $`\ell\ni P`$ the rank $`h`$ of its complement is $`r+1-w_\ell/2`$. The whole contribution is

```math
-P(0,r-a)+\sum_{\ell\ni P}P(r+1-w_\ell/2,r-a)
=\tfrac12(d_P-1)a^2.
```

To see the simplification, use $`\sum_{\ell\ni P}w_\ell=n+(d_P-1)w_P`$: each non-$`P`$ point appears on exactly one line through $`P`$. In particular $`d_P`$ is odd when $`d_P\ge3`$, from parity of the even-weight lines and odd $`w_P`$.

## Final simplification

In the zero-record contribution, expand the binomials and use

```math
\sum_\ell w_\ell=\sum_P d_P w_P,\qquad
\sum_\ell w_\ell^2=n^2+\sum_P(d_P-1)w_P^2.
```

The second identity counts unordered pairs of different points on their unique line, with the individual squares counted once per incident line. The first two terms of that contribution reduce to $`\frac18\sum_P(d_P-1)(2w_P-w_P^2)`$. The $`d_P=2`$ points cancel with the disjoint-pair term. At $`d_P\ge3`$, the crowding-one contribution adds $`\frac18(d_P-1)(w_P-1)^2`$, leaving exactly $`(d_P-1)/8`$. This proves the asserted formula. A connected rank-three simplification has a point on at least three lines: take a basis of three points, and any fourth point gives a third line through one of them. Thus the sum is positive under the stated Dilworth condition.

For disconnected loopless and coloopless matroids on $`2r+2`$ elements, use multiplicativity over connected components. If any component has negative excess (size minus twice rank), $`\omega=0`$. Otherwise excesses sum to two. Components of excess zero or one are handled by the formulas of Fink–Shaw–Speyer; any single excess-two component is handled by the new formula. Loops and coloops give zero as usual.

Independent exact checks used the crowded-flat Ferroni path sum on 495 connected fixtures (93 graphic, 113 binary, 129 ternary, and 160 sparse paving), of which 476 had positive top coefficient. The values matched the Dilworth-plane formula throughout. These checks supplement the proof.

## Prior work and reproducibility (added in the verification campaign)

FSS §12.1–12.2 treat $`n=2r`$ and $`n=2r+1`$. The vanishing for deficient or disconnected $`D`$ is credited above to Berget–Fink (Lemma 7.6) and Larson (Prop. 9.46); the campaign did not reopen those two sources. The chain formula over crowding records is FSS Theorem 10.16 (opened). New here is the closed formula $`\frac18\sum_{d_P\ge3}(d_P-1)`$ at size $`2r+2`$ in every rank.

The fixture computation quoted above is not bundled. The campaign added a SANITY-ONLY replay, [`checks/verify-crowding-small.py`](../checks/verify-crowding-small.py). It compares the formula, including the vanishing clause, with the localization computation of $`\omega`$ on every connected matroid with $`n=2r+2\le7`$, i.e. $`n=4,6`$ (the run over all 1724 matroids on 8 elements was started but stopped unfinished); see [`checks/REPLAY.md`](../checks/REPLAY.md#verify-crowding-smallpy--p2k-crowding-and-size-excess-two). The proof uses no computation.
