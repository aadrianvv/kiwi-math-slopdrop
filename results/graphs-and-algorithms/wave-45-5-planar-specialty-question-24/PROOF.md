> **ID:** `Wave 45.5` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2018
> **Target / Source:** [arXiv:1801.02532](https://arxiv.org/abs/1801.02532)
> **Verification Status:** 🟢 Lean 4 plus documented exact external replay · [exact scope and replay](../../../formalization/SCOPES.md)
> **Supporting Proofs:** [`supporting/PLANAR-SPECIALTY-31-32.md`](supporting/PLANAR-SPECIALTY-31-32.md)
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed. The full table has a hybrid Lean and exact computational replay.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-45-5.md)

---

# Exact planar specialty for every exceptional edge count

**Full answer to Question 24.** Sah and Sawhney, [On the Discrepancy Between Two Zagreb Indices](https://arxiv.org/abs/1801.02532) (2018), ask for the maximum of $`S(G)=\sum_{uv\in E(G)}\min(\deg u,\deg v)`$ over simple planar graphs for every edge count from 10 through 32 except 30. The answer is:

| Edges | Maximum | Edges | Maximum |
|---:|---:|---:|---:|
| 10 | 34 | 21 | 93 |
| 11 | 38 | 22 | 98 |
| 12 | 48 | 23 | 103 |
| 13 | 49 | 24 | 112 |
| 14 | 53 | 25 | 117 |
| 15 | 60 | 26 | 122 |
| 16 | 64 | 27 | 127 |
| 17 | 69 | 28 | 132 |
| 18 | 78 | 29 | 137 |
| 19 | 82 | 31 | 151 |
| 20 | 87 | 32 | 155 |

The 31- and 32-edge cases have an analytic proof in [the companion draft](supporting/PLANAR-SPECIALTY-31-32.md). The cases from 10 to 29 have a finite exhaustive certificate, explained below. It does not enumerate every planar graph; a degree-only upper bound eliminates all but the minimal possible order and three explicit residual profiles.

## Reduction and rigorous upper bound

We can assume connectedness, after discarding isolates and identifying vertices of distinct components in planar embeddings, which does not reduce specialty or change the edge count. Thus an $`m`$-edge graph has between $`n_0=\lceil(m+6)/3\rceil`$ and $`m+1`$ vertices. Write its positive degrees $`d_1\ge\cdots\ge d_n`$; they are a partition of $`2m`$ with $`d_1<n`$ and $`d_1\le m`$.

For each distinct degree $`t`$, let $`H`$ consist of all $`h`$ vertices of degree at least $`t`$. Put $`l=n-h`$, $`D_H=\sum_{v\in H}\deg(v)`$, $`D_L=2m-D_H`$, and $`P(k)=\binom{k}{2}`$ for $`k<3`$ and $`P(k)=3k-6`$ for $`k\ge3`$. A layer bound for $`e(H)`$, when $`l>0`$, is

```math
e(H)\le B(H)=\min\left(P(h),\left\lfloor\frac{D_H-1}{2}\right\rfloor,
m-l,\;m-D_L+\min\left(P(l),\left\lfloor\frac{D_L-1}{2}\right\rfloor\right)\right).
```

Indeed, both sides of the cut have at least one outgoing edge, and contracting $`H`$ in any spanning tree of the connected graph produces a connected multigraph on $`l+1`$ vertices. Thus at least $`l`$ edges of that tree touch $`L`$. Finally $`e(H)=m-D_L+e(L)`$. When $`l=0`$ use $`B(H)=\min(P(h),D_H/2)=m`$. The identity $`S=\sum_t e(G[\deg\ge t])`$ therefore bounds $`S`$ by the sum of these bounds, counting a layer once for each integer threshold that produces it. No graphicality or embedding assumption beyond these necessary conditions is needed to enumerate the candidate degree lists.

## Minimal order and the three residual profiles

At order $`n_0`$ any simple planar graph is a subgraph of a triangulation on the same vertices, with zero, one or two edges deleted. Enumerate these directly. The table above agrees with the resulting maximum except at 26 edges, where minimal order only gives 120.

Next enumerate all nonincreasing partitions of $`2m`$ between the two allowed orders, stopping when the remaining sum cannot supply another positive part and rejecting first degree at least $`n`$. Compare the degree-only upper bound to the minimal-order maximum. For order strictly greater than $`n_0`$, there are just the following exceptions (exponents denote multiplicity):

| Edges | Order | Degree profile | Remaining layer bound |
|---:|---:|---|---:|
| 23 | 11 | $`5^8,4,1,1`$ | 104 |
| 26 | 12 | $`5^{10},1,1`$ | 122 |
| 29 | 13 | $`5^{11},2,1`$ | 138 |

For 23 and 26 edges, remove the two leaves; they cannot be adjacent in a connected graph of this size. The remaining graph is connected and has exactly $`3(n-2)-6`$ edges, so run through all triangulations on 9 or 10 vertices and all pairs of leaf attachment vertices (including repeated choices). The maxima are 103 and 122. For 29 edges, if the degree-2 vertex and leaf are not adjacent, their incident edges are distinct, and the loss from the baseline $`5\cdot29`$ is $`2\cdot3+4=10`$, giving at most 135. If they are adjacent, removing them leaves a triangulation on 11 vertices, and the original graph is recovered by attaching a two-edge pendant path. Direct enumeration gives maximum 134 in this pendant-path family, below the minimal-order 137.

In particular, the value 122 for 26 edges is genuinely attained at a larger order than the smallest possible. A witness is the triangulation with graph6 encoding <code>I|tJHc&#92;@w</code>, with a leaf attached at each of its vertices 0 and 9 in graph6 order. The exact maxima at all other sizes 10–29 already have witnesses of minimal order. The finite code evaluates every edge's weight from its degrees after deletions/additions.

## Reproduction and completeness

The C++17 checker reads one graph6 triangulation per line. It independently counts 4,097,591 triangulation subgraphs, 28,804 pendant extensions, and 1,159,810 admissible degree partitions (including minimal-order partitions so the same outer generator is maintained). It asserts the full output table and all three residual profiles. The provided graph6 catalogue contains 9,149 triangulations, generated by [Brinkmann and McKay's plantri v5.5](https://users.cecs.anu.edu.au/~bdm/plantri/) with <code>plantri -g n</code> for each $`5\le n\le12`$. The catalogue's SHA-256 is <code>025f4d5a1cd04f640e626ea33e5cf955e7f7d4882d19437bc2ca8472cc9a4471</code>.

The independent generator starts from the embedded tetrahedron and splits vertices in every way specified by two distinct neighbors in the rotation around the old vertex. These splits suffice: at order greater than four a triangulation has an edge in no separating triangle. If there are separating triangles, fix an outer face, take an innermost separating triangle, and an edge incident with an interior vertex. Any separating triangle containing that edge would lie in its closed disk, strictly inside in the nesting order, a contradiction. Contracting such an edge preserves a simple sphere triangulation (the endpoints share just the two facial neighbors). Reversing contraction is one of the enumerated splits. In a split move a consecutive arc of incident faces to the new vertex and add the two faces across the split edge.

For deduplication, for every starting directed edge and each cyclic orientation, label vertices breadth first, scanning the cyclic neighbor list from the first incident dart that discovered each vertex. Record all labeled neighbor lists with delimiters, and take their lexicographic minimum. Isomorphic rotation systems (preserving or reversing orientation) give the same string, and a shared string exhibits the explicit isomorphism by matching labels. This both avoids discarding nonisomorphic triangulations and guarantees one representative per simple graph by uniqueness of the sphere embedding of a simple maximal planar graph on at least four vertices.

From the repository root, run:

```bash
bash results/graphs-and-algorithms/wave-45-5-planar-specialty-question-24/checks/replay-planar-specialty.sh
```

This requires Bash, Python 3.10 or later and a C++17 compiler (default `g++`; override via `CXX`). No archive or download is needed. It checks the bundled catalogue digest, verifies the entire 10–29 table with that catalogue and with an independent regenerated one, compares the outputs, then replays the endpoint checks for 31 and 32. See [the fresh replay record](checks/REPLAY.txt).

## Prior art

The fixed-order maxima for triangulations through 12 vertices, appearing here at 12, 15, 18, 21, 24 and 27 edges, were reported by McKay in [his 2017 answer](https://mathoverflow.net/questions/273670/a-conjecture-on-planar-graphs/273694). That computation did not settle whether graphs of larger order with the same edge counts improve the value. The exact fixed-order $`18n-72`$ for $`n\ge13`$ was already a consequence of Sah–Sawhney Theorem 23, not counted here. Their 32-edge witness and the Schmeichel–Hakimi degree-sequence obstruction are prior. Searches for a subsequent answer to Question 24 and the specific intermediate/endpoint values found no matching full answer. This is one complete published-question result, not 22 separate results.

## Prior work and what is new

*(Verification campaign, 2026-12.)* Source: Sah–Sawhney, arXiv:1801.02532 (2018), §5, Question 24: "What is the maximum specialty of a planar graph when restricted to $`N`$ edges with $`N`$ between 10 and 32 but not equal to 30 edges?" (the maximum is over all finite simple planar graphs with $`N`$ edges, any number of vertices). Credited ingredients: the layer identity $`S(G)=\sum_t e(G[\deg\ge t])`$ (summation by parts) and the planar layer bound are Sah–Sawhney's (§4, proofs of Theorems 22–23), going back to McKay's MathOverflow answer 273694 (2017). Sah–Sawhney's Theorem 23 settles $`N\ge33`$. At the end of their §4 they also prove that the icosahedron is optimal for $`N=30`$, and give the witnesses $`I'`$ (32 edges, specialty 155, proved optimal here) and $`I''`$ (31 edges, specialty 149, beaten here by 151). McKay's answer lists the fixed-order maxima 48, 60, 78, 93, 112, 127 for 6–11 vertices; these are the minimal-order values at 12, 15, …, 27 edges. The degree obstruction $`(5^{12},4)`$ is Schmeichel–Hakimi, SIAM J. Appl. Math. 32 (1977) 598–609, Theorem 2, which Sah–Sawhney also use. The triangulation catalogue has 1, 2, 5, 14, 50, 233, 1249, 7595 graphs on 5–12 vertices, the known counts (OEIS A000109; Brinkmann–McKay, plantri). What this writeup adds: the 22 exact values. These need the exclusion of larger orders by the degree-profile scan with three residual profiles, the larger-order optimum 122 at 26 edges, and the analytic endpoint proofs for 31 and 32 edges.

## Reproducibility (campaign note)

The catalogue scan, the larger-order profile scan and the residual enumerations are **THEOREM-CRITICAL** for 10–29 edges; Lean takes them as the explicit premises `CatalogueReplay`, `FiniteProfileCheck` and `TriangulationCatalogueComplete` (see [`checks/LEAN-REPLAY.md`](checks/LEAN-REPLAY.md)). The 31/32-edge degree scan in `replay-planar-specialty-31-32.py` is SANITY-ONLY, since the endpoint proofs are analytic and Lean-checked. The command above (which also uses `formalization/replay/wave45_5_*.{py,cpp}`) ran in about 12 s with `g++` 14.2 and Python 3.13, and reproduced [`checks/REPLAY.txt`](checks/REPLAY.txt) exactly. The generator's per-order triangulation counts go to standard error, so in a captured log they can appear out of order.
