> **ID:** `Wave 51.5` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2023
> **Target / Source:** [arXiv:2305.01923](https://doi.org/10.1007/s00373-024-02817-1)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. The minimal K₅ counterexample for Problem 4(ii) is checked; the 4(i), regular-family and union results are not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** K_5 counterexample and unbounded regular bipartite gap (2024 source DOI:10.1007/s00373-024-02817-1). A negative answer to Problem 4(ii) is already implicit in the source's own bounds, which give χ_1(L(K_9)) ≤ 5 < 6 ≤ χ'_1(K_9); the robust index d−2 of regular class-1 (e.g. regular bipartite) graphs and 2k−1 of K_{2k+1} are stated in the source's Theorem 10 proof; new here are the minimum order 5, the line-graph value ⌈d/2⌉ for d-regular graphs (hence the unbounded gap), and the companion union coefficient 2k+1 → k.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-51-5.md)

---

# The robust line-graph inequality fails, minimally at five vertices

**Theorem.** [Bacsó–Patkós–Tuza–Vizer, *The Robust Chromatic Number of Graphs* (2024), Problem 4(ii)](https://doi.org/10.1007/s00373-024-02817-1), asks whether $`\chi'_1(G)\le\chi_1(L(G))`$ for every simple graph. No: $`K_5`$ has $`\chi'_1(K_5)=3`$ and $`\chi_1(L(K_5))=2`$, and fewer than five vertices cannot give a counterexample. The gap is unbounded, even among regular bipartite graphs. More precisely, for all nonempty $`d`$-regular simple graphs with $`d>0`$,

```math
\chi_1(L(G))=\lceil d/2\rceil.
```

For $`d`$-regular bipartite graphs with $`d\ge3`$, $`\chi'_1(G)=d-2`$. Thus every 4- or 5-regular bipartite graph also gives an infinite class of equalities for Problem 4(i); equality cases across all graphs are not claimed.

A 1-selection is a choice at each vertex of at most one incident edge to delete. The two parameters minimize ordinary chromatic index of the resulting graph and ordinary chromatic number of the resulting line graph, respectively; the latter deletes edges at vertices of the line graph, not edges of the original graph. We use $`\chi_1\ge1`$ on nonempty vertex sets. Statements for original graphs with isolated vertices only are immaterial and use the same common convention on both sides.

## A general line-graph bound

For a monochromatic line-graph color class corresponding to a set $`F`$ of original edges, every edge of $`L((V,F))`$ must be deleted by a selection coming from one of its endpoints, so there are at most $`|F|`$ such edges. With $`a_v=\deg_F(v)`$, counting pairs meeting at a vertex of a simple graph gives $`\sum_v\binom{a_v}{2}\le |F|`$. Equivalently, $`\sum_v a_v^2\le 4|F|`$. Cauchy–Schwarz and $`\sum_v a_v=2|F|`$ now give $`|F|\le |V|`$. For a $`d`$-regular graph this needs at least $`\lceil d/2\rceil`$ classes. The same lower bound argument on every induced subgraph yields the general bound $`\chi_1(L(G))\ge\max_{U\ne\varnothing}\lceil |E(G[U])|/|U|\rceil`$.

For every $`\Delta(G)\le 2k`$, its edges are partitionable into k subgraphs of maximum degree at most two. To see it, embed G in a finite simple $`2k`$-regular graph: take two disjoint copies, join corresponding copies of every vertex with positive deficit, and iterate, at most $`2k`$ times. Degree never overshoots; the maximum deficit drops by one per step and there are no parallel edges. An even regular graph admits a decomposition into 2-factors: orient an Euler tour in each component to get indegree and outdegree k, and use the k perfect matchings of the regular bipartite graph of outgoing versus incoming vertex copies. Hall's theorem and iteration supply such matchings. A matching projects to indegree and outdegree one and hence to unoriented cycles; the original simple graph and single orientation exclude antiparallel double edges. Restrict these factors to the original G. Each produces a line graph of paths, cycles, and isolated vertices. A path's edges can all be selected by its vertices by orienting toward one endpoint, and every cycle coherently; each vertex selects at most one outgoing edge. Use a single color per factor. With $`k=\lceil \Delta(G)/2\rceil`$ this gives the general upper bound and equality for regular graphs.

## The robust index and the counterexamples

In an original $`d`$-regular n-vertex graph, at most n distinct edges can be selected. The remainder has average degree at least $`d-2`$ and needs at least $`d-2`$ edge colors. A $`d`$-regular bipartite graph decomposes into d perfect matchings by Hall's theorem and iteration. The union of two may be deleted by orienting its cycles consistently; the remaining $`d-2`$ perfect matchings give an edge coloring. Thus, for example, $`K_{6,6}`$ has values 4 and 3, and $`K_{d,d}`$ for unbounded d provides the unbounded gap.

In $`K_{2k+1}`$ with $`k\ge2`$, the deletion leaves at least $`(2k+1)(k-1)`$ edges, whereas each matching has at most k edges. Hence at least $`2k-1`$ edge colors are required. Delete the edges of a cyclic Hamilton cycle and use Vizing's theorem on the remaining simple $`(2k-2)`$-regular graph to obtain at most $`2k-1`$; for $`K_5`$ the remainder is just another 5-cycle. The line-graph value is k. In particular $`K_5`$ is a counterexample. Every graph with at most four vertices embeds in $`K_4`$; delete the present edges of a cyclic 4-cycle using its cyclic orientation, leaving a subgraph of a matching. Thus for every such graph with at least one edge the robust index is at most 1, and its nonempty line graph needs at least 1 color. The empty-edge cases cannot yield strict failure.

## Prior work and what is new

- **Source.** C. Bacsó, B. Patkós, Zs. Tuza, M. Vizer, *The robust chromatic number of graphs*, Graphs Combin. 40 (2024), no. 89, doi:10.1007/s00373-024-02817-1 (arXiv:2305.01923). Problem 4 is in the closing section; Theorem 5(iv) is the union bound with coefficient $`2k+1`$ and lower-bound examples with $`(2k+1)/3`$; Theorem 5(vi) the line-graph remark ($`K_4`$, stars).
- **Robust index values are in the source.** Theorem 10 of the source proves $`\delta(G)-2\le\chi'_1(G)\le\chi'(G)-2`$ and, in its tightness paragraph, states that regular class-1 graphs have $`\chi'_1=\Delta-2`$ (removing two colour classes; this covers $`d`$-regular bipartite graphs by König's theorem) and that odd complete graphs attain $`\chi'_1=\Delta-1`$. So $`\chi'_1(G)=d-2`$ for $`d`$-regular bipartite $`G`$ and $`\chi'_1(K_{2k+1})=2k-1`$ ($`k\ge2`$; the remark fails for $`K_3`$, where $`\chi'_1=0`$) are the source's; the proofs above are the same.
- **The bare negative answer is implicit in the source** (see the original text below: $`K_9`$ from two proved bounds; with the odd-complete-graph tightness remark and Theorem 7 applied to the 10-regular $`L(K_7)`$ one already gets $`\chi_1(L(K_7))\le4<5=\chi'_1(K_7)`$).
- **What this writeup adds.** The exact value $`\chi_1(L(G))=\lceil d/2\rceil`$ for every $`d`$-regular $`G`$ (with the density lower bound $`\max_U\lceil|E(G[U])|/|U|\rceil`$ and the upper bound $`\lceil\Delta/2\rceil`$), hence the counterexamples $`K_{d,d}`$ with unbounded gap and the equality families for Problem 4(i); the minimum order 5 ($`K_5`$, with every graph on at most four vertices satisfying the inequality; machine-checked); and the union coefficient $`k`$ in place of $`2k+1`$ (Problem 3(i)), sharp for $`k=2,3`$. The 2-factor decomposition (Petersen), Hall/König, Vizing, Hakimi's orientation theorem and the quasi-unicyclic characterization (source Proposition 1; also Kardoš–Lužar–Soták, Proposition 3.1) are classical or prior. The $`k=3`$ sharpness uses the plane triangulations of F. Kardoš, B. Lužar, R. Soták, *Note on robust coloring of planar graphs*, Opuscula Math. 45 (2025) 103 (arXiv:2401.08324), which have $`\chi_1=3`$ and at most $`3|U|-6`$ edges on every $`U`$.

The original section follows.

### Prior and scope (original text)

The original Theorem 5(vi) proves the two parameters can differ in the opposite direction, e.g. for stars and $`K_4`$; it does not give a negative answer to the inequality they ask in Problem 4(ii). A negative answer is nevertheless already implicit in two other bounds of the same article, although the authors do not draw the conclusion. Their maximum-degree bound (if $`\Delta(G)<3k`$ then $`\chi_1(G)\le k`$; Theorem 7 in the arXiv numbering), applied to the 14-regular graph $`L(K_9)`$, gives $`\chi_1(L(K_9))\le5`$, while their minimum-degree bound ($`\delta(G)-2\le\chi'_1(G)`$; Theorem 10) gives $`\chi'_1(K_9)\ge6`$. So the bare existence of a counterexample should not be read as new. The same two bounds do not settle $`K_5`$: they give only $`\chi_1(L(K_5))\le3`$, which equals $`\chi'_1(K_5)`$. Their pseudoforest interpretation, ordinary matching and 2-factor decompositions, and Vizing's theorem are prior. What is new here is the minimum order of a counterexample, the exact regular families from the edge-pair bound with their unbounded gap, and the companion improvement below. The original, the authors' companion paper on certain graph classes, the planar follow-up, and targeted searches by article IDs and the exact two-parameter statement found no earlier same-scope answer; public GitHub proof search on the preprint ID also yielded no same target. This is a short structural resolution, not a difficult edge-coloring theorem. Problem 2 and the exact-graph conjecture are not claimed. A partial improvement for Problem 3 follows.

## Companion: improved union inequality (Problem 3, not another solve)

Theorem 5(iv) of the same article bounds the robust chromatic number of a union of k graphs by $`(2k+1)\prod_i\chi_1(G_i)`$. The coefficient there can be reduced to k. Indeed, call a graph a pseudoforest if each component has at most one cycle. The authors' Proposition 1 identifies robust coloring with partitioning vertices into induced pseudoforests. A union of k pseudoforests has $`|E(H[U])|\le k|U|`$ for all U. Every graph H with this density condition is robustly k-colorable:

* Remove vertices of degree at most $`2k-1`$ until none remain; the remaining core, if any, is $`2k`$-regular, by the density condition.
* In each connected component of the core, color toward the root of a spanning tree, with all descendants before their parents. Prior to the root, each vertex has at most $`2k-1`$ earlier neighbors, so it can have at most one earlier neighbor of its selected color. These classes are forests. At the root some color has at most two earlier neighbors, and adding a vertex with at most two edges into a forest yields a pseudoforest.
* Reinsert the peeled vertices in reverse order, using a color with at most one earlier neighbor. This cannot create a new cycle.

For graphs $`G_1,\ldots,G_k`$, take one optimal robust coloring of each and restrict to each intersection of color classes. Its induced union is a union of k pseudoforests, so the lemma colors it with k robust colors, using disjoint color palettes for different intersections. This gives

```math
\chi_1\!\left(\bigcup_{i=1}^{k}G_i\right)\le k\prod_{i=1}^k\chi_1(G_i).
```

The coefficient is sharp for k=2 already on the source's cyclic decomposition of $`K_5`$. It is also sharp for k=3: the plane examples with robust chromatic number 3 in [Kardoš–Lužar–Soták](https://doi.org/10.7494/opmath.2025.45.1.103) have at most three edges per vertex in every induced subgraph, so Hakimi's orientation theorem yields a partition into three pseudoforests. The exact best coefficient in general and the version fixing each factor's robust chromatic number at least $`t\ge2`$ remain open here. This companion is a partial, included in the already scored line-graph slot.

## Reproducibility

No bundled computation. The minimal-counterexample claim ($`\chi'_1(K_5)=3`$, $`\chi_1(L(K_5))=2`$, and $`\chi_1(L(G))\le k\Rightarrow\chi'_1(G)\le k`$ for every $`k`$ and every graph on at most four vertices) is checked in Lean: `formalization/KiwiLean/Wave51_5.lean`, theorems `five_vertex_counterexample` and `minimality`. The regular-family, line-graph and union results are not formalized and rely on the written proofs only.
