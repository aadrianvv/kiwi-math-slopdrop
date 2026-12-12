> **ID:** `Wave 51.6` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [arXiv:2601.13906](https://arxiv.org/abs/2601.13906)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Exact all-r original triplet scope (arXiv:2601.13906).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-51-6.md)

---

# The complete triplet classification for random ordered hypermatchings

**Setup and source question (added in the verification campaign).** An ordered $`r`$-matching of size $`n`$ is a partition of $`[rn]`$ into $`n`$ sets of size $`r`$ (edges); an *$`r`$-pattern* is an ordered $`r`$-matching of size 2, written as a word in $`A,B`$ starting with $`A`$. A pattern is *collectable* iff it splits (uniquely) into consecutive blocks $`A^\ell B^\ell`$ or $`B^\ell A^\ell`$; the block half-lengths form its composition $`\lambda_P`$, and two distinct collectable patterns are *harmonious* iff they have the same composition. For a set $`\mathcal P`$ of $`r`$-patterns, a $`\mathcal P`$-clique is a matching in which every pair of edges forms a pattern in $`\mathcal P`$, and $`z_{\mathcal P}(M)`$ is the largest size of a $`\mathcal P`$-clique contained in $`M`$; $`\mathbb{RM}^{(r)}_n`$ is a uniformly random ordered $`r`$-matching of size $`n`$, and a.a.s. means with probability $`1-o(1)`$ as $`n\to\infty`$ with $`r,\mathcal P`$ fixed. Source: Dudek–Grytczuk–Przybyło–Ruciński, LATIN 2026 version arXiv:2601.13906, §2.1 item 3: extend the pair theorem to all triplets of $`r`$-patterns, with the conjecture that for every $`r\ge3`$, if $`\mathcal P`$ consists of three pairwise non-harmonious $`r`$-patterns (at least one collectable), then a.a.s. $`z_{\mathcal P}(\mathbb{RM}^{(r)}_n)=\Theta(n^{1/r})`$. The same conjecture is in the full version arXiv:2507.20374 (v1 July 2025 and v2 February 2026), §8.2.

*Numbering of the source.* "Theorem 1.2", "Theorem 2.2", "Proposition 1" and "§4.3" below follow the arXiv HTML rendering of 2601.13906; in its PDF (LNCS numbering) these are Theorem 2 (single collectable pattern, from Dudek–Grytczuk–Ruciński, JCTB 170 (2025)), Theorem 4 (pairs), Proposition 1, and §4.3 (traces). In the full version arXiv:2507.20374v2 they are Theorem 1.1, Theorem 2.3, Corollary 2.7, and §5.3 (Observation 5.5: mismatch-pair cliques are reconstructible from their traces, so there are at most $`r^{rk}`$ of size $`k`$ on a fixed vertex set).

**Theorem.** Let $`r\ge2`$ be fixed, and let $`\mathcal P`$ be any fixed set of $`r`$-patterns such that no two distinct collectable patterns in $`\mathcal P`$ have the same block composition. If $`\mathcal P`$ includes a collectable pattern, then asymptotically almost surely the largest $`\mathcal P`$-clique in the uniform random ordered $`r`$-matching with $`n`$ edges has size $`\Theta(n^{1/r})`$. This proves the full all-$`r`$ non-harmonious triplet conjecture of [Dudek–Grytczuk–Przybyło–Ruciński (2026), §2.1, item 3](https://arxiv.org/html/2601.13906v1#S2.SS1), and is not restricted to three patterns.

**Full triplet classification.** The further argument below also handles all-mutually-harmonious triples at all uniformities, supplying the remaining part of the source’s all-triplets question. In a mutually harmonious triple, assign each block a two-bit label recording whether its orientation flips in the second and third patterns relative to the first. If three distinct labels occur the exponent is $`1/(r-3/2)`$; if four occur it is $`1/(r-1)`$. For a triplet with no collectable pattern the size is a fixed finite constant determined by the largest realizable clique. All results are in one slot.

If a fixed pattern set instead has **exactly one** harmonious pair, its largest clique has size $`\Theta(n^{1/(r-1)})`$ a.a.s. In particular every $`r=3`$ triplet is now classified: no harmonious pair gives exponent $`1/3`$, exactly one gives $`1/2`$, and all three harmonious gives $`2/3`$ by the authors' Proposition 1 (the only such triplets in uniformity three are fully tripartite). These clauses concern the random size order, not a sharp multiplicative constant.

## Notation and prior inputs

An edge $`e=(e_1<\cdots<e_r)`$ is a tuple of distinct ordered vertices, disjoint from all other edges. A pair pattern records how the two tuples interleave. A collectable pattern has a unique decomposition into blocks $`A^\ell B^\ell`$ or $`B^\ell A^\ell`$; the positive lengths $`\ell`$ form its composition. Two distinct collectable patterns with identical compositions are harmonious. The source's Theorem 2.2 and its proof in §4.3 imply that the number of ordered matchings with $`k`$ edges whose pair patterns belong to a mismatched pair (one collectable and the other not, or two with different compositions) is at most $`r^{rk}`$: their ordinal traces reconstruct the matching. For two noncollectable patterns the clique size is bounded by the ordinary two-color triangle Ramsey bound, since each noncollectable pattern forbids a monochromatic triangle. The same exponential counting bound, with enlarged constant, therefore holds uniformly over pairs that are not harmonious, and for singletons as well (choose a mismatch where available, or use the unique collectable clique at each size as in the source).

We also use the [Klazar–Marcus exponential avoidance theorem](https://arxiv.org/abs/math/0507164) (Adv. in Appl. Math. 38 (2007) 258–266, Corollary 2.2): for a fixed permutation $`\pi`$, the number of ordered hypergraphs (in particular simple matchings) on $`N`$ vertices avoiding the permutation's two-block matching is at most $`C_\pi^N`$. Containment allows retaining just two coordinates of each used edge; other endpoints may be discarded, and isolated vertices ignored. This is the usual ordered-hypergraph form, not a claim that arbitrary ordinary pattern avoidance gives an exponential bound for higher-dimensional permutation tuples.

## A finite two-order Ramsey observation

For any target permutation $`\tau`$ of length $`m`$ and finite palette, there is a host permutation $`\sigma`$ such that, if all pairs of its elements are colored, $`\sigma`$ contains $`\tau`$ on a set where ascending pairs all share one color and descending pairs all share one color. To prove this, use the points of a large rectangular grid with the two total orders: lexicographic row-first and lexicographic column-first. Their comparison defines a permutation on all grid points. For each rectangle with two chosen rows and columns, color it by the ordered pair of colors of its ascending and descending diagonals. Fix a row count large enough for ordinary Ramsey on pairs with the rectangle palette, and a column count sufficiently large so that one can successively thin columns for each pair of rows, retaining at least $`m`$ columns at the end. Each row pair then has a constant rectangle color on the retained columns. Apply ordinary Ramsey to the row pairs to get $`m`$ rows with one rectangle color. The $`m`$ points corresponding to the graph of $`\tau`$ in these rows and columns have the desired property. No estimate on this finite host's size is needed.

## When a rank pair avoids a permutation

For ranks $`i<j`$, project every edge $`e`$ to $`(e_i,e_j)`$ in the inherited vertex order. Say that $`(i,j)`$ is blocked if no harmonious pair of patterns in $`\mathcal P`$ projects to the two different **overlapping** two-edge patterns $`ABAB,ABBA`$ on those ranks. If the projected order starts with the other edge, normalize its names so it starts with A; crossing versus nesting is unchanged. We show that each blocked projection avoids a fixed permutation matching.

Fix $`i,j`$. There are finitely many sets of at most two patterns from $`\mathcal P`$. For non-harmonious sets the exponential counting bound gives at most $`C^m`$ different permutation projections of $`m`$-edge cliques, since each clique determines at most one such projected permutation at the specified ranks. For a harmonious pair in the blocked case, the projection cannot realize both ascending and descending pair types, and therefore cannot yield a permutation with both an ascent and a descent. Thus for sufficiently large $`m`$ there is a permutation $`\tau`$ with both types that does not occur from *any* of these small sets: the factorial number of permutations dominates the finite sum of exponentials. Take its host $`\sigma`$ from the grid observation, with colors the full $`r`$-patterns. If $`\sigma`$ occurred in the $`(i,j)`$-projection of a $`\mathcal P`$-clique, take the corresponding edges and color pairs by their full patterns. The host supplies a copy of $`\tau`$ whose full patterns lie in a two-element subset of $`\mathcal P`$, contradiction. This proves avoidance.

Consequently, a blocked projection of an $`m`$-edge clique has at most $`B^m`$ possible pairings on the prescribed lists of rank-$`i`$ and rank-$`j`$ vertices, even when those lists are interleaved. To apply Klazar–Marcus, order and relabel the union of the lists onto $`[2m]`$; each prescribed-pairing projection then gives an ordered perfect matching avoiding $`\sigma`$.

## From rank projections to counts

Make a graph on the ranks $`1,\ldots,r`$, joining precisely the blocked pairs, and let it have $`b`$ components. An ordinal trace specifies each rank's vertex list and costs at most $`r^{rm}`$ possibilities. In each component, specify the pairings on a spanning tree: by the preceding lemma each costs at most $`B^m`$. Following the pairings ties together all vertices within each component's portion of an edge. A bijection of the $`m`$ partial-edge labels between successive components then costs at most $`m!`$. Thus there is a constant $`A`$ for which the total number of $`\mathcal P`$-cliques on $`[rm]`$ is at most

```math
A^m(m!)^{b-1}.
```

If no harmonious pair exists all rank pairs are blocked, so $`b=1`$. If exactly one harmonious pair $`P,Q`$ exists, label each rank by a bit: is the orientation of its composition block the same or different in $`P`$ and $`Q`$? Ranks in the same block always project to separated pairs; ranks in distinct blocks project to an overlapping pair, and the crossing/nesting relation changes between $`P,Q`$ exactly when those bits differ. Thus the blocked graph is the union of the two bit classes as cliques. Both are nonempty (the first block's orientation is fixed in both patterns, and the patterns differ somewhere). Here $`b=2`$.

## The random matching upper and lower bounds

For $`m\le n/2`$, a specified matching of $`m`$ disjoint $`r`$-edges is present with probability

```math
\prod_{t=0}^{m-1}{r(n-t)-1\choose r-1}^{-1}
\le (D_r/n^{r-1})^m,
```

by exposing these edges successively in the uniform matching. Choose the vertex support, one of at most $`{rn\choose rm}`$ possibilities, and use the counting bound. For $`b=1,2`$, the expected number of $`\mathcal P`$-cliques of size $`m`$ is at most

```math
\binom{rn}{rm} A^m (m!)^{b-1}(D_r/n^{r-1})^m
\le (A' n/m^{r-b+1})^m.
```

When $`r-b+1>1`$, take $`m=\lceil K n^{1/(r-b+1)}\rceil`$ with sufficiently large fixed $`K`$ and use Markov. For $`r-b+1=1`$ the upper bound $`n`$ is immediate. The matching lower bounds are the source's Theorem 1.2 for one collectable pattern ($`b=1`$) and Theorem 2.2 for the harmonious pair ($`b=2`$), by monotonicity. This completes the proof.

## Prior and scope

The authors’ full version [arXiv:2507.20374v2, §8.2](https://arxiv.org/html/2507.20374v2#S8.SS2) still asks the general triplet question and reports additional prior examples: their Dyck families, plus the single $`P_2,P_4,P_9`$ case and the listed partly harmonious $`r=3`$ cases from Ruciński–Sulej, manuscript in preparation (reference 17). It also explicitly notes failure of trace uniqueness for $`P_3,P_5,P_7`$; the proof above never requires trace uniqueness for three patterns. Their Proposition 2.5 supplies the three-label upper bound, as the deletion of a singleton from a two-dimensional cube of patterns; we reproduced its counting argument for clarity. Our band supplies the lower outside the prior partite cases. The full version’s Proposition 2.8 and §8.3 give the Dyck architecture; the non-harmonious theorem here answers the specific conjecture adding both non-Dyck noncollectable 4-patterns to the Dyck family, because its collectable representatives have distinct compositions. The general Equation (8.1) is not settled by that special case.

The published pair theorem, exponential enumeration for mismatch pairs, collectability characterization, single-pattern lower bound, and the all-tripartite $`r=3`$ triplet result are prior. The new steps are the two-order rectangle Ramsey reduction from arbitrary many patterns to two on an induced permutation, blocking the rank projections, and gluing their pairings. The proof needs no finite check in $`r`$; the attached uniformity-three computation independently confirms the projection obstruction in that small setting only.

> **Verification campaign note (2026-12):** no such computation is bundled with this entry (the folder contains only this file). It was not needed: the proof is computer-free. The reviewer's own sanity check of the four-label counting step is described in the [report](../../../review/reports/wave-51-6.md), §6. The companion below completes the three-pattern classification. The differently formulated general mixed-pattern Question 2 is not claimed, although these results give affirmative comparisons in the cases where both sets have no harmonious pair or both have exactly one. Nor do we claim arbitrary-size families containing several harmonious pairs. Title, DOI/preprint number, exact conjecture language, and public proof/registry searches did not locate an earlier same-scope proof at admission.

### Prior work and what is new (verification campaign, 2026-12)

- **Prior, used as black boxes.** Dudek–Grytczuk–Ruciński, JCTB 170 (2025), Prop. 2.1 (collectable characterization; a non-collectable pattern admits no clique of size 3) and the single-pattern theorem $`\Theta(n^{1/r})`$; Dudek–Grytczuk–Przybyło–Ruciński (arXiv:2601.13906 / arXiv:2507.20374v2): the pair theorem (Theorem 2.3 of the full version) including the trace-reconstruction bound $`r^{rk}`$ for mismatch pairs (Observation 5.5, §5.3), Proposition 2.5 (the three-label upper bound, as cube-minus-a-vertex with $`t=0,u=2`$), Proposition 2.6/Corollary 2.7 (partite cases), and the bounded-size case: for sets of non-collectable patterns the clique size is below a multicolour triangle Ramsey number and a.a.s. equals its deterministic maximum (full version §6, Proposition 6.1) — so the "only noncollectable" clause of the classification is already in the source. Klazar–Marcus Corollary 2.2; Gunby–Pálvölgyi, Eur. J. Combin. 82 (2019), Theorem 3.4; Katthän, Electron. J. Combin. 20(1) (2013), Theorem 3.3 and Corollary 3.4 (description and count of the decompositions of an inversion set; the substitution-tree reformulation is §3.4, Theorem 3.13).
- **New here.** (i) The non-harmonious conjecture of §2.1 item 3 / §8.2, for all $`r\ge2`$ and for pattern sets of any size, via the two-order Ramsey reduction, blocked rank projections and Klazar–Marcus; (ii) the $`n^{1/(r-1)}`$ order for sets with exactly one harmonious pair; (iii) the lower bound $`\Omega(n^{1/(r-3/2)})`$ for three-label harmonious triples and the $`O(n^{1/(r-1)})`$ upper bound for four-label triples, completing the order-of-magnitude classification of all triplets; (iv) as a by-product, lower bounds matching Proposition 2.5 for all parameters, a question the authors raise in §8.1 of the full version, and an exponent ($`2/5`$ at $`r=4`$) outside the spectrum listed there.

## Completion: mutually harmonious triplets

Let $`P_1,P_2,P_3`$ be three patterns with the same composition $`(\lambda_1,\ldots,\lambda_s)`$. Within every clique of size $`m`$, the position of each composition-block boundary is forced: all coordinates in block $`j`$ in all edges precede all in block $`j+1`$. This follows by applying the pair pattern to each pair of edges, and follows from the intrinsic rank order for coordinates in the same edge. Inside each block, the $`\lambda_j`$-tuples belonging to different edges never interleave, so the $`m`$ successive chunks of $`\lambda_j`$ vertices are also forced. Only their correspondence between blocks varies.

Normalize the order of the chunks in block $`j`$ by reversing it when the $`j`$-th block of $`P_1`$ has orientation $`B^{\lambda_j}A^{\lambda_j}`$. Label block $`j`$ by the two bits indicating whether its orientation in $`P_2`$ and in $`P_3`$ differs from its orientation in $`P_1`$. The first block has label $`00`$. Three distinct patterns require at least three distinct labels: otherwise one binary column would be all zero or the two columns identical. At most four labels occur, and blocks with the same label have identical normalized order of hyperedges. Thus the matching is determined by the order permutations in one block for each label, relative to the first block.

### Three labels: upper bound

There are two order permutations besides the reference order, and three allowed relative sign vectors among the four outcomes on a pair. This is precisely avoidance of one fixed length-two tuple of two permutations. By [Gunby–Pálvölgyi, Theorem 3.4](https://arxiv.org/html/1707.07809#S3.Thmtheorem4), the number of such permutation pairs is at most $`C^m m^{3m/2}`$. The first moment calculation above now gives $`\binom{rn}{rm}(D_r/n^{r-1})^m C^m m^{3m/2}\le[C'n/m^{r-3/2}]^m`$. Hence the asserted upper bound.

### Three labels: a random antichain band gives the matching lower bound

Generate the uniform matching by taking $`n`$ independent $`r`$-tuples of independent uniforms in $`[0,1]`$, sorting within each tuple, then replacing the $`rn`$ numbers by their global ranks. Order of the iid variables makes this exactly uniform on ordered matchings after forgetting edge labels, with ties of probability zero.

Divide $`[0,1]`$ into $`s`$ equal slabs, one for each composition block, then divide each slab into $`k=\lfloor n^{1/(r-3/2)}\rfloor`$ equal bins. Index bins in the physical direction appropriate to the normalization of each block. Also reverse all normalized indices of a label class if needed so that the **missing** relative pattern among the three labels means coordinatewise increasing after these reversals. The reference label need not be reversed, since the comparison of two edges can always be normalized using rank in the first block.

For a three-dimensional grid point $`x=(x_1,x_2,x_3)\in[k]^3`$, accept a tuple at $`x`$ if its $`\lambda_j`$ coordinates for each block $`j`$ all lie in the bin indexed by the coordinate corresponding to the label of block $`j`$. The bin in question uses the chosen normalization and possible reversal. These events across distinct grid points are disjoint, and the per-tuple probability of every grid point is exactly

```math
\frac{r!}{\prod_j\lambda_j!}\,(sk)^{-r}.
```

The remaining rule is to retain only points in a band

```math
\big|x_1+x_2+x_3-3(k+1)/2\big|\le w,\qquad
w=\lfloor\sqrt{k}\rfloor .
```

This band has $`\Theta(k^2w)`$ cells: one may choose the first two coordinates within a fixed small central fraction of $`[k]`$, and then there are $`\Theta(w)`$ possible third coordinates; the converse bound follows fixing the first two arbitrarily. Therefore the number $`M`$ of accepted tuples is binomial with mean $`\Theta(n k^{5/2-r})=\Theta(k)`$, and $`M=\Theta(k)`$ a.a.s. Conditional on $`M`$, the cell coordinates are independent uniform band points.

On these $`M`$ tuples, make a conflict graph joining pairs that share any coordinate, or that are coordinatewise comparable. For each fixed band point, the probability of sharing a coordinate with an independent band point is $`O(1/k)`$: fixing that coordinate leaves $`O(kw)`$ cells. The probability of comparability is also $`O(1/k)`$: all coordinate differences have the same sign and the sum changes by at most $`2w`$, so there are $`O(w^3)`$ cells, a fraction $`O(w^2/k^2)=O(1/k)`$. Thus, conditional on $`M`$ between two fixed positive constant multiples of $`k`$, the expected number of conflicts is $`O(M)`$. The elementary independence bound $`M^2/(M+2|E|)`$ (average over random vertex order and use Cauchy–Schwarz) and Jensen give an expected independent set maximum of $`\Omega(M)`$. Changing one sampled cell changes that maximum by at most one; the bounded differences inequality then gives a.a.s. an independent set of size $`\Omega(M)`$, uniformly for such $`M`$.

Distinct coordinates guarantee that no two chosen edges share a bin of any block, so they have fully separated chunks in each composition slab. Incomparability excludes the missing sign vector. Thus this independent set gives a $`\{P_1,P_2,P_3\}`$-clique of size $`\Omega(k)`$, proving the full exponent. The band furnishes a time-independent geometric construction, not a heuristic on the graph of conflicts.

### Four labels: inversion decomposition gives exponent $`1/(r-1)`$

Take the representatives in label order $`00,01,10,11`$. Label $`00`$ is the reference order; after normalizing as above, let $`X,Y,Z`$ describe the other three orders. The allowed inversion-sign vectors are $`000,011,101`$. Thus the inversion sets of $`X,Y`$ are disjoint and their union is the inversion set of $`Z`$, and conversely every such decomposition specifies permissible orders. This is the inversion-set bipartition considered by [Katthän, *Decomposing Sets of Inversions*, §3.4](https://arxiv.org/html/1111.3419#S3.SS4).

For completeness, Katthän's structural description bounds the total number of ordered bipartitions over all permutations $`Z`$ by $`C^m m!`$, as follows. In the plane substitution-decomposition tree of $`Z`$, each leaf is one letter and an internal node of degree $`d`$ is a direct sum, a skew sum or an inflation of a simple permutation. At a direct-sum node no external inversions need to be assigned; at a skew-sum node the choices on the external inversion sets are specified by one permutation of its $`d`$ children, at most $`d!`$; at a prime node, all external inversions must be in the same part, so there are at most two choices after specifying one of at most $`d!`$ simple permutations. Thus at each node, specifying both the permutation's local data and the bipartition data costs at most $`4d!`$ possibilities. Plane trees with $`m`$ leaves and no unary nodes number at most $`C_0^m`$, and the number of nodes is at most $`2m-1`$. Also

```math
\prod_{\text{internal }v}(\deg^+(v))!\le m!.
```

Indeed, if the root's $`d`$ child subtrees have $`m_1,\ldots,m_d\ge1`$ leaves, the multinomial coefficient $`m!/\prod m_i!`$ is at least $`d!`$: assign one of the first $`d`$ tokens to each ordered child group in any order, then distribute the remaining tokens in a fixed way. Induct on the tree. The bound follows, including the trivial partitions.

It now follows by the first moment with $`A^m m!`$ as the clique count that the random maximum is $`O(n^{1/(r-1)})`$. Any two patterns are harmonious, so the source's Theorem 2.2 gives the matching lower bound.

## Triplets containing only noncollectable patterns

Each color in the full pair coloring of a clique forbids a monochromatic triangle, so the deterministic clique size is at most $`R(3,3,3)-1`$. Define $`z`$ as the maximum among the finite set of ordered matchings of up to that size, retaining those whose pair patterns all belong to the triplet. This is an exact finite prescription for the constant. Any fixed ordered matching of $`z`$ edges has positive probability in a fixed group of $`z`$ independent iid continuous tuples, as all strict orders of its coordinates have positive probability. Apply this to disjoint groups of $`z`$ tuples; their relative within-group rank events are independent, and are preserved by global ranking. Thus a copy occurs a.a.s. and the random maximum is exactly $`z`$ a.a.s. This completes the order-of-magnitude classification of all triplets asked for in §2.1.

## General band consequence: the published refined-cube upper bound is sharp

The same band proves a matching lower bound for all parameters in [the full version, Proposition 2.5](https://arxiv.org/html/2507.20374v2#S2.SS2). In the authors' notation, $`\pi`$ groups the composition blocks into $`t+1`$ mega-blocks $`T_0,\ldots,T_t`$ containing block 1 in $`T_0`$. The refinement $`\pi'`$ splits just $`T_0`$ into $`u+1`$ mega-blocks, with block 1 in the first. Then for fixed $`u\ge1,t\ge0`$, the difference $`\mathcal C(P,\pi')\setminus\mathcal C(P,\pi)`$ has

```math
z(\mathbb{RM}^{(r)}_n)=\Theta\!\left(n^{1/(r-u-t+1/u)}\right)
\quad\text{a.a.s.}
```

The upper bound is the authors' Proposition 2.5. Their Proposition 2.6 gives a matching lower bound when the larger cube consists of all $`r`$-partite patterns and each of the $`t`$ unsplit classes is a singleton. Here is the full lower bound, including, for example, their Example 2 with exponent $`2/17`$.

Use $`u+t+1`$ bin coordinates, one for each refined mega-block, with orientation normalized by $`P`$. Then distinct bins in every coordinate guarantee the pattern belongs to the larger cube. Membership in the smaller cube is equivalent to coordinatewise comparability on the $`u+1`$ bin coordinates belonging to $`T_0`$, since exactly this relation says no relative flip occurred among those subgroups. The other $`t`$ coordinates are free. Use the same sampling scheme as above, but restrict only those $`u+1`$ designated coordinates to a central sum band of width $`w=\lfloor k^{1-1/u}\rfloor`$ (use $`w=1`$ when $`u=1`$). The band times the free coordinates has $`\Theta(k^{u+t}w)`$ cells, each of probability $`\Theta(k^{-r})`$. For any fixed cell, a coordinate collision still has probability $`O(1/k)`$. Among the restricted coordinates, comparability allows $`O(w^{u+1})`$ choices, and the free coordinates contribute $`k^t`$ choices, so its probability is $`O((w/k)^u)=O(1/k)`$. Set $`k=\lfloor n^{1/(r-u-t+1/u)}\rfloor`$. The selected tuples number $`\Theta(n k^{u+t-r}w)=\Theta(k)`$ a.a.s. The same conflict bound, expected independence estimate, and bounded differences argument give $`\Omega(k)`$ valid tuples. This sharpness conclusion covers every block composition and arbitrary sizes of the refined and unrefined mega-blocks.

As an example for the spectrum question in §8.1, take $`r=4`$, $`P_1=ABABABAB,\ P_2=ABBAABAB,\ P_3=ABABBAAB`$. Their labels are $`00,10,01,00`$ on the four unit blocks, so their largest random clique has size $`\Theta(n^{2/5})`$, outside the previously listed spectrum at $`r=4`$. It is an existence answer, not a classification of the full spectrum.
