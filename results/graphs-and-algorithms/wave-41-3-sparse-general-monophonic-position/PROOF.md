> **ID:** `Wave 41.3` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2021
> **Target / Source:** [Ars Mathematica Contemporanea, DOI 10.26493/1855-3974.3094.bc6](https://doi.org/10.26493/1855-3974.3094.bc6)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. The 11-edge threshold counterexample is checked; the two infinite exact formulas are not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Supporting Proofs:** [`supporting/POSITION-NUMBER-MINIMUM-ORDER-CONE.md`](supporting/POSITION-NUMBER-MINIMUM-ORDER-CONE.md)
> **Scope & Prior-Work Credit:** Exact sparse extremal curves and counterexample to the joint assertion (DOI:10.26493/1855-3974.3094.bc6). The unicyclic bound gp ≤ max(3, L+2) is the k=1 case of Yao–He–Ji (Open Math. 2022) for cacti; pendant extension is the source's Lemma 2.8. The companion minimum-order theorem is contained in the source's own Theorem 2.7 / Corollary 2.9.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-41-3.md)

---

# The proposed minimum-size graphs for joint position numbers are not extremal

For connected simple graphs, let E(n;a,b) be the least edge count among order-n graphs with monophonic position number a and general position number b. A set is in monophonic (general) position if no induced (shortest) path contains three of its vertices. Write mp and gp for the two maxima.

**Theorem.** For all a≥3, E(n;a,a+1)=n for n≥a+4, and E(n;a,a+3)=n+1 for n≥a+9. In the first case no unicyclic example exists at smaller n. In particular the proposed extremality of the constructions before Theorem 3.8 of [Tuite, Thomas and Chandran](https://arxiv.org/html/2106.06827v3#S3.Thmtheorem8) is false. In those two odd-gap cases their proposed optimal edge counts in the stated sufficiently-large ranges are n+2 and n+3. This answers that extremality assertion negatively; determining E for all parameters is a separate, broader problem.

## Gap one: a pentagon and two adjacent attachment vertices

Label a pentagon 0,1,2,3,4 cyclically. Put a−2 leaves at 0 and one leaf at 1. Set L=a−1. Every triple of cycle vertices belongs to an induced path in the cycle (delete an unselected cycle vertex). If a monophonic set contains all L leaves and two cycle vertices, consider the two cycle vertices from either attachment vertex r. A pair of cycle vertices lies together on a cycle path induced and starting at r unless the pair consists of the two cycle neighbors of r: the induced length-three paths in the two directions cover all other pairs. Hence the selected cycle pair must be both N_C(0) and N_C(1), impossible. A set omitting a leaf likewise has size at most (L−1)+2. All leaves and vertex 2 attain L+1: any induced path between leaves sharing a root stays at that root, while an induced path between leaves at different roots must use 01, because the other arc would have chord 01. Thus mp=a.

A general-position set meeting the leaves can contain at most two cycle vertices. Indeed, relative to any leaf's attachment root r, two cycle vertices on the same outward geodesic direction produce a forbidden triple with the leaf; if r itself is chosen, no other cycle vertex can be chosen. With no leaf the size is at most 3 on the pentagon. All leaves together with 2 and 4 give L+2: the pairs of distances from 0 and 1 to 2,4 are respectively (2,1) and (1,2), while d(2,4)=2. None of the three pairwise distances on either core triple is the sum of the others. Shortest leaf-to-leaf paths cannot contain 2 or 4. Thus gp=a+1.

One may lengthen a pendant edge into a pendant path of any length without changing either parameter. For the upper bound, a position set of size at least 3 can contain at most one vertex of that pendant path other than its attachment; two would lie on the induced and shortest path from the farther one to any outside selected vertex (three on the path fail directly). Replacing a single selected pendant vertex by the old leaf preserves whether its triples are forbidden, as every relevant path enters the pendant via the same edge at the root. The same replacement in reverse gives lower bounds. Hence we have a graph with n edges for every n≥a+4. A connected graph with n−1 edges is a tree, where all induced paths are shortest, so E≥n.

For the minimal order among unicyclic examples, if the sole cycle is C3 or C4, every induced path is shortest: the induced portions on that cycle are geodesics and everything outside it has no route choice. Thus any example must have cycle length at least 5. A gp-set meeting the off-cycle vertices can contain at most two cycle vertices, by the direction argument above (an antipode may be assigned to either direction). A gp-set contained in the cycle has size at most three: among four vertices in cyclic order, the average sum of two successive gaps is half the circumference, so some three are on a shortest path. Consequently gp≤max(3,n−3), implying n≥a+4.

## Gap three: a theta graph and the obstruction for fewer edges

A unicyclic graph with L leaves satisfies gp≤max(3,L+2). To see this, delete the cycle edges, making trees rooted at the cycle vertices. If a gp-set spans two or more of the trees, its off-cycle vertices in each tree are an antichain under descent from the root, since otherwise the path from an outside member to the farther selected descendant passes through the nearer member. An antichain of off-cycle vertices has at most as many members as that tree supplies leaves to the whole graph. With at most two cycle vertices when an off-cycle vertex is selected, this proves the bound for spanning sets (otherwise the set lies on the cycle). A gp-set confined to one tree has size at most the number of its tree leaves, which can exceed its contribution to L by at most one, the root. Every leaf set is monophonic, and mp≥2 for the nontrivial graphs considered here. Thus gp−mp≤2 for unicyclic graphs, and it is zero for trees.

For a matching example at cyclomatic number 2, join vertices 0 and 1 by the three internally disjoint paths
`01, 0-2-3-4-1, 0-5-6-7-8-9-1` and attach leaf 10 at 0 and leaf 11 at 5. The base has n=12, e=13, mp=3, gp=6. Both numbers can be verified by the accompanying [dependency-free replay](checks/sparse-position-replay.py): recursive extension generates exactly the induced paths, while BFS distance equality detects exactly the geodesic triples. Check all 4-sets and 7-sets against those two respective forbidden-triple families; witnesses of the lower bounds are {2,10,11} and {2,4,6,9,10,11}. The finite certificate is only for this fixed 12-vertex base, not an order-by-order search.

Duplicate leaf 10 into t+1 leaves sharing root 0. In any position set, at most t vertices are lost by mapping all chosen leaves there to their single representative; no forbidden triples are created, since paths between remaining vertices are unchanged when extra leaves are deleted. Conversely the two displayed witnesses may replace their leaf 10 by all the new leaves: any triple containing two of them would need its third vertex to be the root 0, which is not selected. Thus mp=3+t and gp=6+t. Pendant lengthening supplies all larger orders. The unicyclic obstruction and the construction now give E(n;a,a+3)=n+1 as claimed.

## Prior work and what is new

- **Source.** J. Tuite, E. J. Thomas, U. Chandran S. V., *On some extremal position problems for graphs*, Ars Math. Contemp. 25 (2025) #P1.09 (arXiv:2106.06827). In §3, after defining $`\mathrm{ex}^-(n;a;b)`$ (least size of an order-$`n`$ graph with $`\mathrm{mp}=a`$, $`\mathrm{gp}=b`$) and noting $`\mathrm{ex}^-(n;2;3)=n`$, the authors write: "For other values of a and b we conjecture that the following construction is extremal", followed by Theorem 3.8 ($`\mathrm{ex}^-\le n+\frac{b-a}{2}+1`$ for equal parity and $`n\ge\frac{5b-3a}{2}+4`$; $`\mathrm{ex}^-\le n+\frac{b-a+3}{2}`$ for opposite parity and $`n\ge\frac{5b-3a+11}{2}`$). The theorem above refutes that conjecture for $`b=a+1`$ and $`b=a+3`$, $`a\ge3`$, in the whole stated range. The published version has the same text and numbering as arXiv v3.
- **Known ingredients.** Trees have $`\mathrm{mp}=\mathrm{gp}`$ (source Theorem 1.1). The unicyclic bound $`\mathrm{gp}\le\max(3,L+2)`$ is the case $`k=1`$ of the cactus bound $`\mathrm{gp}\le\max\{3,2k+t\}`$ of Y. Yao, M. He, S. Ji, *On the general position number of two classes of graphs*, Open Math. 20 (2022) 1021–1029, doi:10.1515/math-2022-0444 (statement as summarised in Kimura–Kim–Katayama, arXiv:2611.29136, §1). Growing a pendant path at a simplicial vertex lying in an optimal mp-set and an optimal gp-set preserves both numbers (source Lemma 2.8, from Thomas–Chandran–Tuite–Di Stefano, DAM 354 (2024) 72–82, arXiv:2012.10330).
- **What this writeup adds.** The exact values $`E(n;a,a+1)=n`$ ($`n\ge a+4`$) and $`E(n;a,a+3)=n+1`$ ($`n\ge a+9`$) for all $`a\ge3`$, which refute the conjectured extremality of the Theorem 3.8 constructions in these two families, and the minimum order $`a+4`$ of a unicyclic example with $`(\mathrm{mp},\mathrm{gp})=(a,a+1)`$.
- **Companion.** The supporting minimum-order theorem (orders $`n\ge b+2`$ exactly, for $`a<b\le3a/2`$) is contained in the source's own Theorem 2.7 and Corollary 2.9 ($`\mu(a,b)=b+2`$ and "there exists a graph … of order n if and only if n ≥ b+2" for $`3\le a<b\le2a`$, with the lower bound Lemma 2.6 and the graphs of Lemmas 2.4–2.5); see the note in that file.

The original section follows.

### Original-question scope and priority (original text)

The source explicitly proposes the section's constructions as extremal in its joint minimum-size problem, immediately before Theorem 3.8. The counterexamples refute that assertion for entire parameter families, not just for small orders outside its stated range. This is unrelated to the same paper's Conjecture 4.5 on circulants (already refuted on MathDB and fully classified in Cinna Davis's repository). The older [Thomas–Chandran–Tuite–Di Stefano paper](https://arxiv.org/abs/2012.10330) offers unicyclic mp formulas, the realization theorem, and a distinct question about possible orders, but its a+1 realization uses a half-wheel rather than a unicyclic graph and does not resolve joint least edge count. Known tree/cycle facts and pendant lengthening are not claimed as new. Searches by title, section/number, both graph parameters, extremal edge count and unicyclic/bicyclic keywords did not locate either joint minimum formula or a prior disproof of the suggested extremality. Priority remains provisional.

The separate published minimum-order question has a substantial near-diagonal result in [the companion](supporting/POSITION-NUMBER-MINIMUM-ORDER-CONE.md). It does not receive a second credited complete solve.

## Reproducibility

Role: **MIXED.** The infinite families rest on the written proofs; the base values of the gap-three theta graph ($`n=12`$, $`e=13`$, $`\mathrm{mp}=3`$, $`\mathrm{gp}=6`$) are established by the bundled exhaustive check (theorem-critical for that base). The gap-one instance $`a=3`$, $`n=11`$ is also machine-checked in Lean (`formalization/KiwiLean/Wave41_3.lean`, theorems `witness` and `beats_proposed_size`).

```
python3 checks/sparse-position-replay.py
# expected (12 lines, < 1 s, standard library only):
# n=7..11 gap-one bases (mp,gp)=(a,a+1) for a=3..7;
# n=12 e=13 (mp,gp)=(3, 6) for the theta base;
# six companion bases, last line: n=14 e=45 (mp,gp)=(8, 12); witnesses [...]
```

The script enumerates all induced paths by recursive extension and all geodesic triples by BFS distances, then checks that no $`(k+1)`$-set avoids the forbidden triples and that a $`k`$-set does.
