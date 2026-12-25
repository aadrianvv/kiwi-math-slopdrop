> **ID:** `Wave 5.7` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2018
> **Target / Source:** [Pilipczuk (2018), workshop #21](https://web.math.princeton.edu/~pds/barbados18/openproblems2018.html)
> **Verification Status:** ✅ Lean 4 checks the full ranked bounded-width result and the sharp planar width-three family · [scope and replay](../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Credits general polynomial sparsifier (Pilipczuk); retained scope is the bounded-treewidth quadratic improvement.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-5-7.md)

---

# Exact quadratic Steiner sparsifiers at bounded treewidth

**Source question.** [Pilipczuk, Barbados 2018 #21](https://web.math.princeton.edu/~pds/barbados18/openproblems2018.html): does every unweighted plane graph with a simple outer boundary of length k admit an O(k²)-edge subgraph containing an optimal Steiner tree for every boundary subset, or is there a superquadratic obstruction?

**Precise source wording (added in verification).** "Let $`G`$ be a connected graph embedded in the plane such that the infinite face of $`G`$ is surrounded by a simple cycle $`\partial G`$. A subgraph $`G'\subseteq G`$ is called a Steiner sparsifier if for every $`A\subseteq V(\partial G)`$ there exists a connected subgraph $`H`$ of $`G'`$ that contains $`A`$ and has minimum number of edges among all connected subgraphs of $`G`$ that contain $`A`$." The source recalls the naive bound $`|\partial G|\,2^{|\partial G|}`$, the polynomial bound of Pilipczuk–Pilipczuk–Sankowski–van Leeuwen (exponent 142), and that the grid needs quadratically many edges, and asks: "Is the quadratic dependence the correct one? Or maybe one can provide a superquadratic example?" (item 21 of the rendered 2018 list). Throughout, for $`A\subseteq V(G)`$, $`\mathrm{st}_G(A)`$ is the minimum number of edges of a connected subgraph of $`G`$ containing $`A`$ (0 if $`|A|\le1`$; such a minimum subgraph is a tree), and "$`G'`$ preserves Steiner trees for $`X`$" means $`\mathrm{st}_{G'}(A)=\mathrm{st}_G(A)`$ for all $`A\subseteq X`$ — equivalent to the source's definition when $`X=V(\partial G)`$.

**What is proved here.** (i) The partial theorem below (bounded treewidth, any terminal set spanned by a tree with at most $`L`$ edges); for plane graphs with simple outer boundary of length $`k`$ and treewidth at most $`w`$ it gives a Steiner sparsifier with at most $`k(w+1)w+2^{2w+4}k(k-1)=O(4^w k^2)`$ edges. (ii) A width-3 planar family needing $`k^2/8`$ edges. The source question for general plane graphs (unbounded treewidth) is **not** answered.

**Partial theorem.** In any finite simple unweighted graph of treewidth at most w, let X be a set of k≥1 terminals spanned by a tree of at most L edges. There is a subgraph preserving the minimum Steiner tree size for **every** subset of X, with at most

```math
(2k) \binom{w+1}{2} + (4k) 2^{2w+2} L
```

edges. Hence for fixed w the answer is yes on the bounded-treewidth part of the planar question, with L=k−1. Quadratic order is already necessary for a family of width at most 3. The unrestricted planar question remains open here.

## Proof of the upper bound

Take a tree decomposition of width w, with indexing tree T and bags B_t. Choose one home bag per terminal. Let T₀ be the minimal subtree containing all home bags. Define the core nodes C to be those home bags and all nodes of degree at least 3 in T₀. Since every leaf of T₀ is a home bag, the number of core nodes is at most 2k (including the case of only one home bag). (A tree with ℓ≥2 leaves has at most ℓ−2 nodes of degree at least 3; there are at most k home bags, so |C|≤k+(k−2)<2k when T₀ has at least two nodes, and |C|=1 otherwise.)

Each component of T−C has one or two neighboring core nodes. It has at least one because T is connected and C is nonempty. If it had three, the minimal paths linking those three nodes would branch at a node inside that component, which would be a branching node of T₀ and thus a core node, a contradiction. There are at most |C|−1 components with two neighbors: replacing each by an edge between its two neighbors yields an acyclic graph on C, since a cycle would give a cycle in T. Group all the components with exactly one neighbor sharing that neighbor. The two-neighbor components and the one-neighbor groups give fewer than 4k pieces of decomposition nodes.

Assign each graph edge to any one bag containing both ends. Keep the edges assigned to a core bag. For each of the other pieces, consider the subgraph of edges assigned to its bags, with interface the union of the one or two neighboring core bags (include interface vertices as isolated vertices if necessary). If a vertex occurs in both a piece and the rest, the running-intersection property puts it in a neighboring core bag. This also applies to a terminal occurring in a piece because its home bag is a core bag. Thus the interface contains all vertices of the piece shared with other edge sets and all terminals of X incident to a piece edge. Every interface has at most 2(w+1) vertices.

For every interface subset with minimum local Steiner tree size at most L, retain one such tree in the piece. Ignore unrealizable subsets and local optima larger than L; singletons cost zero. Each piece adds at most 2^(2w+2)L edges. The kept core edges add at most (2k)binom(w+1,2).

Fix any subset of X and any minimum Steiner tree for it. Its size is at most L, using the given tree for X. Its edges in a piece split into connected components; for each component keep the connectivity of its intersection with the interface by replacing it with a minimum local Steiner tree on that intersection. Such a tree costs no more than the component and was retained because the component has at most L edges. Components with at most one interface vertex can be discarded: they contain no terminals outside the interface, and can never be needed as a path between interface vertices. (In detail, assume $`|S|\ge2`$, so every leaf of the minimum tree is a terminal. A vertex of a piece that is not in its interface is incident only to edges of that piece, so a component K with at most one interface vertex meets the rest of the tree in at most that vertex; all other vertices of K are non-terminals, hence K would contain a non-terminal leaf of the tree unless K has no edges.) Across all pieces the replacements preserve connectivity of the original terminals (each original path between terminals can be followed through the core edges and replaced piece segments). Their union has no more edges than the original. Deleting any unnecessary cycles yields an optimal tree inside the retained subgraph.

For the planar specialization, the outer boundary cycle minus one edge spans X using k−1 edges. In particular this also covers fixed-outerplanarity graphs by [Bodlaender’s treewidth bound](https://cgi.di.uoa.gr/~sgk/teaching/GT/Bodlaender98-bt.pdf) for fixed outerplanarity. Forest interiors with a simple outer boundary are a special case, even with multiple attachments to the same boundary vertex.

## Sharp quadratic family at width three

For k divisible by 8, take a k-cycle on the boundary and one center attached to each cycle vertex by an internally disjoint spoke of length k/8. This is a planar subdivision of a wheel, of treewidth at most 3: for an unsubdivided wheel with boundary v₀,…,vₖ₋₁ and center c, the bags {c,v₀,vᵢ,vᵢ₊₁} for i=1,…,k−2 make a path decomposition, and subdividing edges does not raise width above 3 (attach a path of bags of size at most three to an existing bag containing the edge endpoints). For any pair of opposite boundary vertices, their unique shortest path uses their two full spokes and has length k/4. The boundary path has length k/2, and any route through the center that first or last moves along the cycle has strictly greater cost than k/4. Hence every spoke is forced by some pair and k²/8 edges are necessary.

## Why a distance-only approach does not suffice in general

Take just three spokes, each of length L=4, between a center and three boundary vertices on a 21-cycle with gaps of 7. A boundary-to-boundary shortest path never uses a spoke: any path through the center uses two full spokes of total length 8, replaceable by a boundary path of length 7 between those endpoints. But the optimal tree on the three spoke endpoints is the 12-edge star. A tree avoiding the center cannot beat 14, the union of two of the three 7-edge arcs, and a tree using only two spokes can be improved by replacing them with a 7-edge arc. Therefore even the union of all boundary-to-boundary shortest paths misses a Steiner-optimal tree for a triple.

## Prior work and what is new

- [Pilipczuk–Pilipczuk–Sankowski–van Leeuwen, arXiv:1306.6593](https://arxiv.org/abs/1306.6593) (FOCS 2014; *ACM Trans. Algorithms* 14 (2018)) prove an unrestricted planar Steiner sparsifier of polynomial size (exponent 142 according to the workshop text), not a quadratic bound. The workshop text already notes the quadratic grid lower bound (grids have unbounded treewidth).
- Tree decompositions, splitting along a decomposition into boundaried pieces, and keeping one optimal local solution per interface subset are standard dynamic-programming / protrusion-replacement ideas; the treewidth bound $`3k-1`$ for $`k`$-outerplanar graphs is Bodlaender, *Theoret. Comput. Sci.* 209 (1998) 1–45, Theorem 83 (verified in the linked PDF).
- Related but different: $`O(k^2)`$ exact *cut/flow/distance* sparsifiers for planar graphs with all terminals on one face (Krauthgamer–Rika, arXiv:1702.05951; Goranci–Henzinger–Peng, arXiv:1702.01136) — these do not preserve Steiner trees.

What this writeup adds: an explicit subgraph sparsifier with at most $`2k\binom{w+1}2+4k\,2^{2w+2}L`$ edges for every graph of treewidth at most $`w`$, hence $`O_w(k^2)`$ for the planar question restricted to bounded treewidth, and the width-3 family showing that quadratic size is needed even there. Searches run: the workshop page; arXiv/web searches for "Steiner sparsifier" with planar / outer face / bounded treewidth / quadratic; the PPSvL paper. No earlier statement of the bounded-treewidth quadratic bound was found; this is a negative search result, not a priority certificate. Neither the bound nor the distance-only obstruction excludes or proves the desired unrestricted O(k²) bound.

## Reproducibility

[`wave5_7_ranked_closure`](../../formalization/KiwiLean/Wave5_7Closure.lean)
proves the complete ranked bounded-treewidth statement: the general exact upper
bound, its outer-cycle specialization, and the matching quadratic lower bound for
the explicit subdivided wheel. The closure includes the width-three decomposition,
a crossing-free straight-line drawing whose rim is the entire outer triangle
boundary, opposite-pair forcing, and the final edge count.

From `formalization/`, run `./replays/check-wave5-7-cold.sh`. The strict
31-module cold replay passed with source hashes, warnings as errors,
`--error=hasSorry`, and 43 axiom reports using only `propext`, `Classical.choice`,
and `Quot.sound`. The separate distance-only illustration and the
unbounded-treewidth question are not covered by this closure. See
[the verification record](../../formalization/WAVE5-7-SCOPE.md).


No computation is theorem-critical. `python3 checks/check_steiner_width.py` (standard library, under 1 s) builds the sparsifier of the proof on 70 random small tree decompositions and compares exact Steiner optima for all 1,100 terminal subsets (SANITY-ONLY). Commands and expected output: [`checks/REPLAY.md`](checks/REPLAY.md). In verification the width-3 family was also checked independently for $`k=8,16,24,32`$ (unique shortest path between opposite boundary vertices of length $`k/4`$, exactly $`k^2/8`$ forced edges, treewidth heuristic bound 3) and the 21-cycle example (no boundary-to-boundary shortest path uses the centre; the 3-terminal optimum is 12); see the report.
