> **ID:** `Wave 16.7` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2025
> **Target / Source:** [Penev–Sandeep–Supraja–Taruni (2025/26), Questions 4](https://arxiv.org/abs/2505.19913)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-16-7.md)

---

# Short exchanges for even extremal path partitions

**Scope.** Penev, Sandeep, Supraja and Taruni, [Questions 4.1 and 4.2](https://arxiv.org/html/2505.19913v2#S4) (2025 preprint, 2026 journal), ask to classify biconnected even graphs whose isometric path partition number or induced path partition number equals n−ν, where ν is the maximum matching size. We settle the triangle-free and paw-free subclasses, and the 7-connected claw-free subclass. The general questions remain open. We also obtain a linear deficit in bounded-degree connected triangle-free graphs with perfect matchings.

**Statement (verification campaign).** For a graph $`G`$ on $`n`$ vertices with matching number $`\nu(G)`$, $`\mathrm{ipp}(G)`$ (resp. $`\mathrm{indpp}(G)`$) is the least number of vertex-disjoint isometric (resp. induced) paths covering $`V(G)`$; the source proves $`\mathrm{indpp}\le\mathrm{ipp}\le n-\nu`$ and calls $`G`$ IPP-extremal (resp. IndPP-extremal) when $`\mathrm{ipp}(G)=n-\nu(G)`$ (resp. $`\mathrm{indpp}(G)=n-\nu(G)`$). Its Questions 4.1–4.2 (§4 of arXiv:2505.19913v2) ask which biconnected even graphs are IPP-, resp. IndPP-extremal. This file proves, for both notions simultaneously:
1. a connected even triangle-free graph is extremal if and only if it is $`K_2`$ or $`C_4`$; more precisely, if $`M`$ is a perfect matching with $`|M|\ge3`$ of a connected triangle-free graph, two edges of $`M`$ can be replaced by one isometric 4-vertex path or three edges by two induced 3-vertex paths; and a connected triangle-free graph with a perfect matching, maximum degree $`\Delta`$ and $`n\ge6`$ has $`\mathrm{ipp}\le\lfloor n/2-(n/2)/(12\Delta-9)\rfloor`$;
2. a connected even complete multipartite graph of order $`2N`$ is extremal if and only if its largest part has size at most $`N`$ and either $`2N\le4`$ or at most one part is not a singleton and that part has at most three vertices; with Olariu's theorem and item 1 this answers Questions 4.1–4.2 on paw-free graphs;
3. an even, claw-free, 7-connected graph is extremal if and only if no two of its nonedges are disjoint (the complement's edges form a star or a triangle, or there are none); the same holds for even graphs with minimum degree at least $`(n+6)/2`$, without claw-freeness.

Questions 4.1 and 4.2 remain open in general.

We use the source's Proposition 2.2: an even connected IPP-extremal graph has a perfect matching. Since induced path partitions include isometric path partitions, the same necessity holds for IndPP-extremality. In a graph with perfect matching, the benchmark is n/2. All below count vertices in paths, not edges.

## 1. Triangle-free graphs: exact characterization and short certificates

**Theorem.** A connected even triangle-free graph is IPP-extremal or IndPP-extremal exactly when it is K2 or C4. In any connected triangle-free graph with a perfect matching M of size at least three, one can improve on M by replacing either two of its edges by one isometric 4-vertex path, or three of its edges by two disjoint isometric 3-vertex paths.

Let the blocks be the two-vertex edges of M. Between two blocks the cross edges form a matching: if one vertex had both opposite endpoints as neighbors, these three vertices would make a triangle. Thus the cross edges are empty, a single edge, or a perfect matching between the two blocks.

If two blocks have exactly one cross edge, write the resulting 4-vertex path as x–a–b–y. If its endpoint distance is three, replace those two matching edges by the path. Otherwise x and y have a common neighbor z, outside the two blocks. Write z' for its partner in M. The paths z'–z–x and a–b–y are disjoint induced 3-vertex paths and contain exactly the six vertices in these three blocks. The first is induced by triangle-freeness, and the second by the single-cross-edge assumption.

If all nonempty cross edge sets are perfect matchings, the quotient on the blocks is connected. With at least three blocks it has a block A with two distinct neighbors B,C. For each endpoint of A take its neighbor in B and its neighbor in C and form a 3-vertex path with that endpoint as center. Both paths are induced by triangle-freeness and they cover the six vertices. Every induced 3-vertex path is isometric. This proves the claimed exchange. For two blocks the only connected triangle-free possibilities with perfect matching are P4 and C4; the first has an isometric spanning path, while the second has no induced spanning path. The one-block case is immediate.

**Quantitative corollary.** For maximum degree Δ and n≥6, the partition number is at most n/2 − (n/2)/(12Δ−9). The right-hand side can be rounded down. To see this, choose a maximal family of k vertex-disjoint exchanges above, where disjointness is in matching blocks and shortest paths are assessed in the original graph. At most 3k blocks are selected. Call an unselected block touched if it has an edge to a selected block. There are at most 6(Δ−1)k touched blocks since every selected vertex has its matching partner selected. For any untouched block, every nonempty cross-edge set to another block must be a perfect cross matching: the single-cross proof would otherwise have its common neighbor (if needed) outside selected blocks, because no selected vertex is adjacent to either vertex of the untouched block. An untouched block cannot have two block-neighbors, because the two-cross-matching construction would yield an unused exchange. Moreover a touched block cannot have two untouched neighbors, by the same construction. Connectivity and k≥1 now make untouched blocks distinct leaves attached to touched blocks. Thus n/2≤3k+12(Δ−1)k. Applying all k exchanges simultaneously proves the corollary.

## 2. Paw-free graphs

By [Olariu's paw-free graph theorem](https://doi.org/10.1016/0020-0190(88)90143-3), a connected paw-free graph is triangle-free or complete multipartite. In the complete multipartite case let the order be 2N. Perfect matching is equivalent to largest part size at most N: necessity follows since every vertex of that part is matched outside; sufficiency follows by taking one vertex from each of the two largest parts repeatedly, which maintains the size bound at every two-vertex deletion.

**Theorem.** A connected even complete multipartite graph is IPP-extremal or IndPP-extremal exactly when it has a perfect matching, and either 2N≤4 or there is at most one nonsingleton part and that part has size at most three.

Indeed, paths have at most three vertices in both models. Every three-vertex path has its endpoints in one part and its center in another. If at most one part is nonsingleton and its size is at most three, at most one triple can occur. The total excess of path lengths over two must be a positive even number to beat N, so one triple is insufficient. Similarly, no partition beats N for order at most four when all paths have size at most three.

Otherwise, we construct two disjoint triples with the remainder matchable. Denote by an endpoint pair two chosen vertices in the same part.
- If the largest part has size at least four and two parts have size N, the graph is K_{N,N}. Remove three from each part and split them into two triples with centers on opposite sides.
- If the largest part has size s≥4 and no other part has size N, use four endpoints from that part. Its remainder has size at most N−4. The total amount by which other parts exceed N−3 is at most two: any such part has size at least N−2, three such parts plus the largest would exceed 2N, and a part of size N−1 plus another of size N−2 plus the largest also exceeds 2N. Choose two centers outside the largest part to meet these demands. All remaining parts then have size at most N−3, as needed.
- Suppose all parts have size at most three and at least two are nonsingletons. If N≥6, take endpoint pairs from any two nonsingletons and any two additional vertices as centers; the centers can be assigned because they cannot both lie in the same chosen endpoint part. The remaining part sizes are at most N−3 automatically. If N=5, choose endpoint parts to include as many size-three parts as possible, and use at least one center in the third size-three part if it exists. This leaves size at most two everywhere. If N=4, choose endpoint parts to include every size-three part. Among the other parts at most two parts are nonsingletons; use a center in each of these. Arbitrary remaining centers can always be assigned because at most one unused vertex belongs to each endpoint part. This leaves size at most one. For N=3 the eligible part-size lists are (3,3), (3,2,1), (2,2,2), and (2,2,1,1); in the first choose a triple of each orientation, and in the others take two different endpoint parts and assign the two leftover vertices as centers (the (3,2,1) center in the size-three part goes to the size-two endpoint pair).

Together with the triangle-free case this settles both classifications on the entire paw-free class.

## 3. Highly connected claw-free graphs

**Packing lemma (no claw-free assumption).** Let G be at least 6-vertex-connected. If G has two disjoint nonedges, it contains two vertex-disjoint induced 3-vertex paths.

There is an induced 3-vertex path because G is connected and not complete. Let S be its three vertices and Q the remaining graph. A noncomplete Q immediately supplies a disjoint second path, since Q is connected. Assume Q is a clique. Every vertex of S has at least four neighbors in Q by the minimum degree bound.

If two disjoint nonedges each cross from S to Q, give each a center in Q adjacent to its endpoint in S. Each endpoint in S has at least four choices, of which at most two are forbidden Q endpoints and at most one is the other center. This gives the two paths. The only other case is a disjoint pair consisting of a nonedge uv within S and a nonedge wx with w the third vertex of S and x in Q. If u and v have at least two common neighbors in Q, choose one other than x as the center for uv and choose another center for wx as above. If they have at most one common neighbor in Q, their exclusive Q-neighborhoods are both nonempty. Choose a from the exclusive neighborhood of u and b from that of v. The nonedges ub and va are disjoint cross nonedges, a case already settled.

**Theorem.** If G is even, claw-free and at least 7-vertex-connected, it is IPP-extremal or IndPP-extremal if and only if the nonedges of G have no disjoint pair, i.e. they form a star or triangle (allowing no edges).

By [Sumner's matching theorem](https://doi.org/10.1090/S0002-9939-1974-0323648-6), every connected even claw-free graph has a perfect matching. If there are disjoint nonedges, remove the two 3-vertex paths supplied by the lemma. The remainder is connected, even and claw-free, so a perfect matching exists there. It completes the two isometric paths to a partition of size n/2−1. Conversely, if no two nonedges are disjoint, two disjoint induced paths on at least three vertices are impossible. Any induced 4-vertex path would itself provide two disjoint nonedges. With at most one triple available, neither model improves.

The same argument works under 6-connectivity if every deletion of six vertices leaves a perfect matching. In particular it applies without claw-freeness at minimum degree at least (n+6)/2: after deleting six vertices the minimum degree is at least half the remaining order, giving a matching by Dirac's theorem; the original minimum degree implies vertex connectivity at least seven since any disconnected induced remainder from fewer than seven deletions would have two components each of order at least half the remaining order plus one when the deletion size is six or less.

## Prior work and what is new (verification campaign)

Credited ingredients: the bound $`\mathrm{indpp}\le\mathrm{ipp}\le n-\nu`$, the perfect-matching necessity (Proposition 2.2) and the reduction of both classifications to the biconnected even case (Corollaries 3.3–3.4) are from Penev, Sandeep, Supraja and Taruni, [arXiv:2505.19913](https://arxiv.org/abs/2505.19913) (v2, July 2026; Discrete Appl. Math. 392 (2026) 260–273). The structural inputs are classical: Olariu, *Paw-free graphs*, Inform. Process. Lett. 28 (1988) 53–54; Sumner, *Graphs with 1-factors*, Proc. Amer. Math. Soc. 42 (1974) 8–12; Dirac's theorem; and the standard bound $`\kappa(G)\ge2\delta(G)-n+2`$ (used, in the form argued in §3, for the minimum-degree variant). Chakraborty, Müller, Ordyniak, Panolan and Rychlicki (MFCS 2024, LIPIcs, doi:10.4230/LIPIcs.MFCS.2024.39; Theor. Comput. Sci. 1075 (2026) 115910) give a polynomial algorithm for isometric path partition on cographs, which includes complete multipartite graphs, but no closed classification. What this writeup adds: the explicit extremal lists for triangle-free, complete multipartite (hence paw-free) and 7-connected claw-free graphs, the bounded-degree deficit bound, and the two packing/exchange lemmas. A search (verification campaign, December 2026; arXiv, citing works of the source, OpenAlex, Zenodo) found no earlier or parallel work containing these classifications.

**Reproducibility.** The proof uses no computation. The replay described in the next paragraph is not bundled with this entry. An independent exhaustive check made in the verification campaign (ipp and indpp computed exactly by subset dynamic programming) confirmed item 1 on all connected even graphs with at most 6 vertices and 600 random connected triangle-free graphs on 8 and 10 vertices, item 2 on all complete multipartite graphs of order at most 14, item 3 on 1,458 random 7-connected claw-free graphs of order 8–12, and the packing lemma on 627 random 6-connected graphs of order 7–10; see the [review report](../../review/reports/wave-16-7.md).

### Original prior-art note

The source already classifies the odd case and block graphs, identifies
the connected even perfect-matching necessity, and gives K4, the diamond,
and C4 as examples; these are not claimed here. The cograph path-partition
algorithm of [Chakraborty et al.](https://doi.org/10.1016/j.tcs.2026.115910)
also computes this invariant on complete multipartite graphs. The explicit
subclass lists and the bounded-degree short exchange statements above
were not located in targeted source-title, theorem, and subclass searches.
Priority remains provisional.

The exact replay tested 2,116 complete multipartite profiles through order
22, 584 triangle-free biconnected even perfect-matching graphs (exhaustive
through six vertices, sampled on eight), and 2,200 clique-remainder
packing instances. The separate exploratory fixed-matching scan through
order ten found no counterexample to the stronger general claim that an
improving even biconnected graph with a perfect matching has a suitable
isometric 4-vertex path or two 3-vertex paths whose complement has a
perfect matching. That broader claim is not used above.
