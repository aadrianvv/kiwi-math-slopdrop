> **ID:** `Wave 27.8` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2023
> **Target / Source:** [arXiv:2304.06453 Problem 2](https://arxiv.org/abs/2304.06453)
> **Verification Status:** ✅ `KiwiLean.Wave27_8.wave27_8_ranked_closure` proves the actual injective Boolean-cube embedding with every graph distance preserved. Connectivity is proved from unique root medians, and the strict two-module cold replay passed with 4 allowed-axiom reports. [Exact scope and replay](../../../formalization/WAVE27-8-PARTIAL-CUBE-SCOPE.md)
> **Parallel Work Notice:** Parallel independent work with FlareZ123/sniper (Dec 8, 2026; our private draft dated Dec 7). No claim of first public disclosure.
> **Scope & Prior-Work Credit:** [Parallel with FlareZ123/sniper, Dec 8 2026] Private draft dated Dec 7. Scoped strictly to Hellmuth–Thekkumpadan Puthiyaveedu (2023) Problem 2 (partial-cube embedding); a separate archive section addressing Dec 2026 arXiv:2612.06800 Problem 5.2 is omitted under our Q4-2026 courtesy policy.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-27-8.md)

---

# Every K2,3-free graph with a medico vertex is a partial cube

**Published target.** [Hellmuth–Thekkumpadan Puthiyaveedu (2023), Problem 2](https://arxiv.org/pdf/2304.06453) ask whether every $`K_{2,3}`$-free $`k`$-median graph embeds isometrically in a median graph or a hypercube. We give an affirmative answer and an explicit labeling. This is distinct from the regular hypercube question; only the 2023 partial-cube embedding question (Problem 2) is included here.

**Statement (added in the verification campaign).** Graphs are finite, simple and undirected, as in the source. For vertices $`x,y`$ let $`I(x,y)`$ be the set of vertices on shortest $`x,y`$-paths. A vertex $`o`$ is *medico* if $`|I(o,x)\cap I(o,y)\cap I(x,y)|=1`$ for all $`x,y`$ (source, Definition 3.1); a *$`k`$-median graph* is a graph with at least $`k\ge1`$ medico vertices. A graph is $`K_{2,3}`$-free if no two distinct vertices have three distinct common neighbours (for the bipartite graphs considered here this is the same as having no induced $`K_{2,3}`$). *Claim:* every finite $`K_{2,3}`$-free graph $`G`$ with at least one medico vertex $`o`$ admits a map $`x\mapsto S_x`$ into finite sets with $`d_G(x,y)=|S_x\triangle S_y|`$ for all $`x,y`$; that is, $`G`$ is a partial cube (an isometric subgraph of a hypercube, hence also of a median graph). This answers Problem 2 of the source affirmatively for every $`k\ge1`$. The source question reads (arXiv v1, end of §4): "Is every $`K_{2,3}`$-free $`k`$-median graph an (isometric) subgraph of a median graph or a hypercube?"; the published version (Ars Math. Contemp. 25 (2025), P3.06) asks "… an (isometric) subgraph of a hypercube?". Both are answered.

A medico vertex $`o`$ is a vertex for which every triple $`(o,x,y)`$ has exactly one common interval point. We use the source's conclusions that such a finite graph is connected and bipartite (source, Observation 3.2 and Proposition 4.2). Root it at $`o`$, write $`r(x)=d(o,x)`$, and call a neighbor at rank $`r(x)-1`$ a predecessor. Each edge joins consecutive ranks. A vertex below another lies on one of its shortest paths from the root, and descending paths are geodesics. Distance-two vertices of the same rank $`j`$ have exactly one common neighbor of rank $`j-1`$, since that neighbor must be their median with $`o`$. In particular this applies to two distinct predecessors of any vertex.

**Theorem.** In every such $`K_{2,3}`$-free graph there is a labeling $`x\mapsto S_x`$ by finite sets of coordinates, of size $`r(x)`$, with $`d(x,y)=|S_x\triangle S_y|`$. The coordinates may be taken to index exactly the nonroot vertices having a unique predecessor.

### Constructing the next layer

The root receives the empty set. Inductively assume all vertices of rank below $`j`$ have been labeled isometrically, every upward edge between them adds one coordinate, and every coordinate first introduced at a one-predecessor vertex occurs only on vertices reachable from that vertex by an increasing path.

For $`v`$ at rank $`j`$, if it has exactly one predecessor $`p`$, let $`S_v=S_p\cup\{v\}`$, where $`v`$ is a genuinely new coordinate, unique to this birth. If it has at least two predecessors, use the union of their labels. To see the union has size exactly $`j`$, those predecessor labels all have size $`j-1`$ and pairwise differ in exactly one removal and one addition, because the predecessors are at distance two. Any such family with at least three members is either made of sets sharing a fixed $`(j-2)`$-element subset, or consists of subsets of a common $`j`$-element set. This elementary dichotomy follows by taking two sets $`C+a,C+b`$: every third is either $`C+c`$ or $`(C-d)+a+b`$; a genuine member of one form and one of the other form would differ in four positions. For a pair alone the union has the desired size already.

In the shared-core case with three members, the unique common lower neighbor of each pair has label their intersection, by size and the upward-edge property from earlier layers. The same labeled lower neighbor would be adjacent to all three predecessors, as is $`v`$, producing a $`K_{2,3}`$, impossible. Thus the union has size $`j`$. In all cases upward edges add one coordinate. The coordinate birth property propagates, since each inherited coordinate is in the label of some predecessor.

### Verifying distances in the next layer, using uniqueness rather than just existence

For each predecessor $`p`$ of $`v`$ let $`a_p`$ be the unique element of $`S_v\setminus S_p`$. These elements are distinct for distinct predecessors by the inductive injectivity on lower ranks. We prove that the labeling at rank $`j`$ preserves distances first to all lower ranks, then between distinct vertices of the new rank.

Take $`v`$ at rank $`j`$ and $`x`$ of lower rank. Their median with $`o`$ lies strictly below $`v`$, so a shortest path from $`v`$ to $`x`$ starts at a predecessor of $`v`$. Hence

```math
d(v,x)=1+\min_{p\prec v}d(p,x)
=|S_v\triangle S_x|+2\min_{p\prec v}\mathbf 1_{\{a_p\in S_x\}}.
```

If $`v`$ has a single predecessor, its new coordinate is absent in $`S_x`$. Otherwise, suppose all $`a_p`$ are in $`S_x`$. For each $`p`$ take the rooted median $`m_p`$ of $`p,x`$. Its label is $`S_p\cap S_x`$: upward edges give containment in the intersection, and the rank of the median equals $`(r(p)+r(x)-d(p,x))/2`$, the size of that intersection by induction. These labels differ for distinct $`p`$, since the removed $`a_p`$'s are all in $`S_x`$. But every $`p`$ realizes the same value of $`1+d(p,x)`$ when all $`a_p`$ are in $`S_x`$, and hence $`m_p`$ lies on an $`v,x`$-geodesic via $`p`$. It is below both $`v`$ and $`x`$; this produces multiple medians with $`o`$, a contradiction. Thus the minimum indicator is zero. This also establishes the median-intersection identity for each mixed-rank pair once its distance is known, by the same rank argument.

Now take distinct $`v,x`$ of rank $`j`$. Their median lies strictly below both, so exactly the displayed distance calculation applies, using the mixed-rank case for each $`p,x`$. If $`v`$ has more than one predecessor, the same uniqueness contradiction applies, now via the mixed-rank median-intersection identity. If it has a single predecessor and the new coordinate of $`v`$ occurred in $`S_x`$, the birth property would give an increasing path from $`v`$ to $`x`$. Their equal rank would imply $`v=x`$, excluded. Thus the minimum is again zero. In particular distance preservation implies injectivity in the new layer. By induction the finite graph embeds isometrically into the binary cube on the coordinates. Each new coordinate is introduced only at a vertex with a single predecessor as claimed.

**Prior-art boundary.** The source gives the medico condition, bipartiteness, and the rooted local square facts, and explicitly asks Problem 2 after noting a lack of counterexamples or proof. The pairwise-neighbor label dichotomy is elementary. The construction and the distance argument forcing some removable label to be absent on the other endpoint resolve the separate partial-cube question. Targeted searches did not locate an earlier equivalent solution.

### Prior work and what is new

*(Section added in the verification campaign, 2026-12.)*

- **Source.** M. Hellmuth and S. Thekkumpadan Puthiyaveedu, *On a generalization of median graphs: $`k`$-median graphs*, arXiv:2304.06453 (2023); Ars Math. Contemp. 25 (2025), no. 3, P3.06, doi:10.26493/1855-3974.3134.87b. Used: Definition 3.1 (medico vertex, $`k`$-median graph), Observation 3.2 (a graph with a medico vertex is connected), Proposition 4.2 ($`k`$-median graphs are bipartite); Problem 2 is the question answered.
- **Special case already known.** If the medico vertex has eccentricity at most 2, the graph is bipartite of radius at most 2, and then "partial cube $`\Leftrightarrow`$ $`K_{2,3}`$-free" is Lemma 6 of B. Brešar and S. Klavžar, *Crossing graphs as joins of graphs and Cartesian products of median graphs*, SIAM J. Discrete Math. 21 (2007) 26–32. The layer-by-layer argument above handles arbitrary eccentricity; the medico condition is what replaces the radius bound.
- **Later related work.** Yan, Xie, Huang and Xu, *Modularity and hypercube characterizations for $`k`$-median graphs*, arXiv:2612.06800 (December 2026), answer the source's Problem 1 and prove that finite $`r`$-regular $`K_{2,3}`$-free $`k`$-median graphs are $`Q_r`$; they do not address Problem 2. A parallel independent solution is noted in the header (FlareZ123/sniper, December 2026; not compared in the campaign because github.com was unreachable).
- **What is new here.** The affirmative answer to Problem 2 for every $`k\ge1`$, by an explicit rank-by-rank labeling whose coordinates are the non-root vertices with a unique predecessor. The mathematics is checked in Lean (see the header link).

- **Zenodo record** (added in the verification campaign, 11 December 2026). The same theorem is stated in Z. He, *Metric geometry from one global medico vertex*, Zenodo [10.5281/zenodo.25067709](https://doi.org/10.5281/zenodo.25067709) (record created 10 December 2026, after this collection's public release), Theorem 3: every finite connected induced-$`K_{2,3}`$-free graph with a medico vertex embeds isometrically into a finite hypercube, which answers Problem 2. Its proof adds a vertex of maximal rank at a time, labels it by the union of its lower neighbours' labels (a fresh coordinate when there is one lower neighbour), uses $`K_{2,3}`$-freeness to exclude a common $`(j-2)`$-core and uniqueness of rooted medians to verify the distances: the same argument as here, ordered vertex by vertex instead of layer by layer. The same record also answers Problem 3 (Wave 22.7) and, in its Theorem 1, Problem 5.2 of arXiv:2612.06800, the subject of the section omitted below.

> **Q4-2026 courtesy omission:** A separate follow-up section in the private archive addressing Problem 5.2 of a December 2026 preprint (`arXiv:2612.06800`) has been omitted from this public release under our Q4-2026 courtesy policy (and is not hashed in `WITHHELD-Q4-2026.md` because this slot overlaps parallel December 2026 work on `FlareZ123/sniper`).
