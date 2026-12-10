> **ID:** `Wave 27.8` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2023
> **Target / Source:** [arXiv:2304.06453 Problem 2](https://arxiv.org/abs/2304.06453)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Parallel Work Notice:** Parallel independent work with FlareZ123/sniper (Dec 8, 2026; our private draft dated Dec 7). No claim of first public disclosure.
> **Scope & Prior-Work Credit:** [Parallel with FlareZ123/sniper, Dec 8 2026] Private draft dated Dec 7. Scoped strictly to Hellmuth–Thekkumpadan Puthiyaveedu (2023) Problem 2 (partial-cube embedding); a separate archive section addressing Dec 2026 arXiv:2612.06800 Problem 5.2 is omitted under our Q4-2026 courtesy policy.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.

---

# Every K2,3-free graph with a medico vertex is a partial cube

**Published target.** [Hellmuth–Thekkumpadan Puthiyaveedu (2023), Problem 2](https://arxiv.org/pdf/2304.06453) ask whether every $`K_{2,3}`$-free $`k`$-median graph embeds isometrically in a median graph or a hypercube. We give an affirmative answer and an explicit labeling. This is distinct from the regular hypercube question; only the 2023 partial-cube embedding question (Problem 2) is included here.

A medico vertex $`o`$ is a vertex for which every triple $`(o,x,y)`$ has exactly one common interval point. We use the source's conclusions that such a finite graph is connected and bipartite. Root it at $`o`$, write $`r(x)=d(o,x)`$, and call a neighbor at rank $`r(x)-1`$ a predecessor. Each edge joins consecutive ranks. A vertex below another lies on one of its shortest paths from the root, and descending paths are geodesics. Distance-two vertices of the same rank $`j`$ have exactly one common neighbor of rank $`j-1`$, since that neighbor must be their median with $`o`$. In particular this applies to two distinct predecessors of any vertex.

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

> **Q4-2026 courtesy omission:** A separate follow-up section in the private archive addressing Problem 5.2 of a December 2026 preprint (`arXiv:2612.06800`) has been omitted from this public release under our Q4-2026 courtesy policy (and is not hashed in `WITHHELD-Q4-2026.md` because this slot overlaps parallel December 2026 work on `FlareZ123/sniper`).
