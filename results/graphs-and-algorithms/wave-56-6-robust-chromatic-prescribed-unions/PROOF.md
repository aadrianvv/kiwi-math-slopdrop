> **ID:** `Wave 56.6` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2023
> **Target / Source:** [arXiv:2305.01923](https://doi.org/10.1007/s00373-024-02817-1)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/prescribed-robust-union-replay.py`](checks/prescribed-robust-union-replay.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits source Thm. 5(iv) factor-1 sharpness; retained scope is arbitrary prescribed-factor amplification/interval.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-56-6.md)

---

# The spectrum of robust chromatic numbers with prescribed factor values

**Published question.** Bacsó–Patkós–Tuza–Vizer, [*The Robust Chromatic Number of Graphs*, Problem 3](https://doi.org/10.1007/s00373-024-02817-1), ask how the robust chromatic number of a union compares with the product of those of the factors, specifically including factors whose values are all at least $`t\ge2`$. Write $`c(G)=\chi_1(G)`$; the source identifies this with the minimum number of induced pseudoforests in a vertex partition. A pseudoforest has at most one cycle in each connected component.

For $`k\ge2`$ let $`b_k`$ be the largest $`c(X)`$ over graphs whose edges can be partitioned into $`k`$ pseudoforests. This is a finite integer. Given **any** prescribed positive factor values $`q_1,\ldots,q_k`$, put $`Q=\prod_i q_i`$. Then the set of values of $`c(\bigcup_i G_i)`$ on graphs over a common vertex set with $`c(G_i)=q_i`$ is exactly the integer interval

```math
\boxed{[\max_i q_i,\ b_k Q]\cap\mathbb Z.}
```

In particular, if all $`q_i\ge2`$, the union can be strictly below, equal to, or strictly above the product, for every given tuple of factor values. For $`k=2,3`$ the upper endpoint is explicitly $`kQ`$. For general $`k`$, the answer reduces the unknown upper endpoint to the scalar extremum $`b_k`$, with $`\lceil(2k+1)/3\rceil\le b_k\le k`$; we do not claim the exact numerical sharp coefficient for $`k\ge4`$.

## Upper bound and the scalar extremum

Take optimal robust colorings of the factors. The induced union inside each intersection cell is a union of $`k`$ pseudoforests. Such a union has an edge partition into $`k`$ pseudoforests, by assigning each edge to one factor containing it. So it requires at most $`b_k`$ colors, and disjoint palettes across at most $`Q`$ cells give the upper bound. The lower endpoint follows by monotonicity.

The density bound $`e(X[U])\le k|U|`$ for all subsets $`U`$ lets one peel vertices with degree at most $`2k-1`$; the remaining core, if any, is $`2k`$-regular. In a spanning tree of each component, take vertices in an order where nonroots precede their parent. Greedily color each nonroot with a color having at most one earlier neighbor, and the final root with a color having at most two earlier neighbors. This yields forests before each component root and pseudoforests afterward. Reinserting the peeled vertices in reverse similarly keeps all color classes pseudoforests. This proves $`b_k\le k`$; this upper-bound argument is already in the companion section of [Wave 51.5](../wave-51-5-bacso-patkos-tuza-vizer-robust-line-graph/PROOF.md), not part of the new claim. The previously used decomposition of $`K_{2k+1}`$ into $`k`$ two-factors gives $`b_k\ge \lceil(2k+1)/3\rceil`$, as classes of a clique have capacity three. These bounds agree at $`k=2,3`$.

## Sharpness: amplify one cell without losing any colors across cells

Choose a graph $`X`$ attaining $`b_k`$, and a pseudoforest edge partition into $`F_1,\ldots,F_k`$. Use $`Q`$ cells indexed by tuples in $`\prod_i[q_i]`$. Put $`M=2b_kQ+1`$ disjoint copies of $`X`$ in each cell. On this vertex set, define $`G_i`$ to contain the copies of $`F_i`$ within each cell, and all edges between vertices whose $`i`$-th coordinates differ. In the coloring by the $`i`$-th coordinate of $`G_i`$, every color induces only disjoint copies of $`F_i`$, so $`c(G_i)\le q_i`$. The union is the complete join of the $`Q`$ cells, each a disjoint union of the $`M`$ copies of $`X`$.

In any robust coloring of the union with $`r<b_kQ`$ colors, declare for each color a primary cell in which it has the most vertices. If a primary cell has at least three vertices of a color, no other cell has two of that color: their cross edges would contain $`K_{3,2}`$, which has two independent cycles in one connected component. If its primary cell has at most two, all others have at most two as well. Hence, in any one cell, at most $`2r`$ vertices have colors not primary there. Since $`M>2r`$, there is a copy of $`X`$ inside that cell using only colors primary there. This copy requires $`b_k`$ colors. Every cell thus requires $`b_k`$ distinct primary colors, impossible with $`r<b_kQ`$. So the main union attains $`b_kQ`$.

To enforce exact prescribed factor values, add private disjoint vertex blocks: on the $`i`$-th private block put $`K_{3q_i}`$ in $`G_i`$ and leave it edgeless in all other factors. Their contributions ensure $`c(G_i)=q_i`$, and by disjoint-union additivity as a maximum they do not increase the union parameter beyond $`b_kQ`$.

## No missing values

Start with only the private blocks, where the union parameter is $`\max_iq_i`$, and then add the main graph's edges one at a time to their factors until the construction is finished. Every factor stays at its prescribed value: the private block is always present, and the main factor remains a subgraph of its final robust $`q_i`$-colorable graph. The union parameter is monotone and increases by at most one per edge addition, because one endpoint of the added edge can be given a new singleton color. The complete integer interval is thereby obtained.

The amplification argument concerns the original prescribed-factor comparison, not the unrelated line-graph question answered in Wave 51.

## Prior work and what is new

Source: G. Bacsó, B. Patkós, Zs. Tuza, M. Vizer, *The robust chromatic number of graphs*,
Graphs Combin. 40 (2024), article 89 ([arXiv:2305.01923](https://arxiv.org/abs/2305.01923),
3 May 2023). In the arXiv version, Problem 3 asks (i) for matching lower and upper bounds on
$`\chi_1(G_1\cup\dots\cup G_k)`$ and (ii), for $`k,t\ge2`$, for a comparison with
$`\prod_i\chi_1(G_i)`$ when every $`\chi_1(G_i)\ge t`$. Prior ingredients: the pseudoforest
characterization (Proposition 1(i)), monotonicity and disjoint-union rule (Theorem 5(i),(ii)),
$`\chi_1(K_n)=\lceil n/3\rceil`$ (Example 1), and Theorem 5(iv): always
$`\chi_1(G_1\cup\dots\cup G_k)\le(2k+1)\prod_i\chi_1(G_i)`$, and for some graphs
$`\chi_1(G_1\cup\dots\cup G_k)\ge\tfrac{2k+1}{3}\prod_i\chi_1(G_i)`$ (Hamilton decomposition of
$`K_{2k+1}`$, all factors equal to 1). The coefficient
improvement $`2k+1\to b_k\le k`$ is the companion section of Wave 51.5 of this collection.
What this writeup adds: for every prescribed tuple $`(q_1,\dots,q_k)`$ the exact set of
attainable union values is $`[\max_i q_i,\,b_kQ]`$ (amplification by primary cells and the
one-edge-at-a-time interpolation), which answers Problem 3(ii) completely and reduces
Problem 3(i) to the single constant $`b_k`$ (exact for $`k=2,3`$). Searches of arXiv, Zenodo
and the two follow-ups ([arXiv:2305.01927](https://arxiv.org/abs/2305.01927),
[arXiv:2401.08324](https://arxiv.org/abs/2401.08324)) found no earlier statement of this kind.

## Reproducibility

Computation role: SANITY-ONLY (the lower bound is the written primary-cell argument).

```
python3 checks/prescribed-robust-union-replay.py
```

Standard library only; runtime under 0.1 s. Expected output: six lines, for the tuples
(1,2), (2,2), (2,3), (1,1,2), (1,2,2), (2,2,2), ending
`(2, 2, 2): all factors have the explicit colorings; sharp endpoints 2 and 24.` The script
checks that the circular-distance classes of $`K_{2k+1}`$ ($`k=2,3`$) are pseudoforests, that
each colour class of the stated colouring of every factor induces a pseudoforest, that
distinct cells differ in some coordinate, that $`M>2(kQ-1)`$, and that $`K_{3,2}`$ is not a
pseudoforest. The printed endpoints are the theorem's values, not computed optima.
