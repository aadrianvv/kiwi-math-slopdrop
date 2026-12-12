---
id: Wave 51.5
rank: 125
path: results/graphs-and-algorithms/wave-51-5-bacso-patkos-tuza-vizer-robust-line-graph/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NEW-EXTENSION — the negative answer to Problem 4(ii) is implicit in the source's own bounds, and the robust-index values d−2 (regular class 1) and 2k−1 (K_{2k+1}) are in its Theorem 10; new: χ_1(L(G)) = ⌈d/2⌉ for d-regular G, minimum order 5, union coefficient k
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The K_5 counterexample (Lean), the line-graph formula χ_1(L(G)) = ⌈d/2⌉ for regular G, the regular bipartite gap and the union coefficient k are correct; the scope line over-claimed the robust-index values, which the source's Theorem 10 already states, and was corrected.
---

## 1. Statement reviewed

Robust chromatic index $\chi'_1(G)=\min_f\chi'(G_f)$ and robust chromatic number $\chi_1(H)=\min_f\chi(H_f)$ over 1-selections $f$ (each vertex deletes at most one incident edge). The entry proves: (a) $\chi'_1(K_5)=3>2=\chi_1(L(K_5))$, and every graph on $\le4$ vertices satisfies $\chi'_1\le\chi_1(L(\cdot))$; (b) $\chi_1(L(G))\ge\max_U\lceil|E(G[U])|/|U|\rceil$ and $\le\lceil\Delta/2\rceil$, so $=\lceil d/2\rceil$ for nonempty $d$-regular $G$; (c) $\chi'_1(G)=d-2$ for $d$-regular bipartite $d\ge3$, so $K_{d,d}$ gives an unbounded gap, and 4-/5-regular bipartite graphs give equality (Problem 4(i)); (d) $\chi'_1(K_{2k+1})=2k-1$ ($k\ge2$); (e) companion: $\chi_1(G_1\cup\dots\cup G_k)\le k\prod\chi_1(G_i)$ (Problem 3(i)), sharp for $k=2,3$.

Source: arXiv:2305.01923v1 (opened; Graphs Combin. 40 (2024) #89). Definitions 1–2 match the entry. Problem 4: "(i) Describe further infinite classes of graphs whose members G satisfy the equality χ′1(G) = χ1(L(G)). (ii) Does χ′1(G) ≤ χ1(L(G)) hold for every graph G?" Problem 3(i): matching bounds for the union of k graphs. Answer (a)–(c) addresses 4(ii) fully (negative) and gives families for 4(i); (e) improves Theorem 5(iv) without settling Problem 3.

Lean (`formalization/KiwiLean/Wave51_5.lean`, statements read): `five_vertex_counterexample : IndexAtMost K5 3 ∧ ¬IndexAtMost K5 2 ∧ LineAtMost K5 2 ∧ ¬LineAtMost K5 1` and `minimality : n ≤ 4 → LineAtMost G k → IndexAtMost G k` (all $k$, all labelled graphs on $\le4$ vertices). Selections are modelled as `pick` maps (picking oneself or a non-neighbour deletes nothing), which is the source's 1-selection. This is exactly claim (a); the 🟡 badge and SCOPES text are accurate.

## 2. Correctness

Read in full (the parts not in Lean): the density lower bound (an induced class $F$ of $L(G)$ must be quasi-unicyclic, so $\sum_v\binom{a_v}{2}\le|F|$, then Cauchy–Schwarz gives $|F|\le|V|$); the upper bound via a $2k$-regular simple supergraph, Petersen 2-factorization through Euler orientation and König/Hall, and per-factor line graphs being paths/cycles; the robust-index lower bound (at most $n$ deleted edges) and the two-matching deletion for regular bipartite graphs; $K_{2k+1}$ (matching size $k$, $(2k+1)(k-1)$ surviving edges, Hamilton-cycle deletion plus Vizing); the union lemma (peeling vertices of degree $\le2k-1$, the core is $2k$-regular by density, post-order colouring with pigeonhole giving $\le1$ earlier same-colour neighbour except $\le2$ at each core root, reinsertion as pendant vertices; classes stay pseudoforests), and the reduction from $k$ robust colourings via intersections of colour classes. Sharpness checks: $k=2$ on the source's Hamilton decomposition of $K_5$ ($\chi_1(K_5)=2$); $k=3$ on the Kardoš–Lužar–Soták triangulations ($\chi_1=3$, $\le3|U|-6$ edges, Hakimi gives three pseudoforests). Recomputed $K_{6,6}$ values 4 and 3. No error found.

## 3. Edge cases and hypotheses

$d=1,2$: $\chi_1(L)=1$, $\chi'_1\le0$ or small, no issue; $d=3$ bipartite gives $1<2$ (opposite direction, consistent with source Theorem 5(vi)). The source's tightness remark "odd complete graphs" is false for $K_3$ ($\chi'_1(K_3)=0$); the entry correctly restricts to $k\ge2$. Edgeless graphs excluded by convention on both sides.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Bacsó–Patkós–Tuza–Vizer, arXiv:2305.01923 / Graphs Combin. 40 (2024) #89 | Problems 3, 4; Prop. 1; Thms 5(iv),(vi), 7, 10 | opened and read (definitions, Thm 5, Thm 7, Thm 10 with proof, §6) |
| Bacsó–Patkós–Tuza–Vizer, arXiv:2305.01927 (certain graph classes) | prior-work screen | opened; text search for line graphs / chromatic index: nothing relevant |
| Kardoš–Lužar–Soták, arXiv:2401.08324v2 / Opuscula Math. 45 (2025) 103 | $k=3$ sharpness examples | opened and read §§1–3 (plane triangulations with $\chi_1=3$) |
| Hakimi orientation theorem, Petersen, König/Hall, Vizing | classical tools | standard; not re-opened |

## 5. Prior work

arXiv API: `abs:"robust chromatic"` (4 hits: the source, its companion 2305.01927, KLS 2401.08324, one unrelated), `abs:"robust chromatic index"` (0), `all:"1-selection" AND all:robust` (only 2305.01927 relevant), `abs:"robust coloring" AND abs:graph` (3, different notion), `abs:pseudoforest AND abs:"line graph" AND abs:coloring` (0). Semantic Scholar citations of 2305.01923: 4 (KLS; Patkós–Tuza–Vizer q-ary vectors; two unrelated 2026 journal items). Zenodo API: `"robust chromatic"`, `"robust chromatic index"`, `2305.01923` (0 each), `"1-selection" graph`, `"robust coloring" line graph` (noise only). Local He corpus: one record mentions Bacsó (Grundy domination, 25040524) — unrelated; none on robust colouring.

Findings: source Theorem 10 (proof, tightness paragraph) already states $\chi'_1=\Delta-2$ for regular class-1 graphs and $\chi'_1=\Delta-1$ for odd complete graphs, i.e. claims (c) and (d) on the index side; the entry's scope line called "the exact values for regular graphs" new — corrected. The negative answer is implicit in the source (the entry itself says so for $K_9$; with the tightness remark and Theorem 7 even $K_7$: $\chi_1(L(K_7))\le4<5$). Classification NEW-EXTENSION: new are the line-graph formula $\lceil d/2\rceil$, the minimum order 5, and the union coefficient $k$.

## 6. Reproducibility

No bundled scripts; nothing in the proof depends on computation beyond the Lean check of (a), which was not built (brief). Reproducibility note added to the file.

## 7. Changes made

- 3f584c2 [Wave 51.5] Credit the source's Theorem 10 for the robust-index values; state what is new

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` scope/credit column: "K_5 is the smallest counterexample to Bacsó–Patkós–Tuza–Vizer Problem 4(ii) (Lean), and χ_1(L(G)) = ⌈d/2⌉ for d-regular G gives an unbounded gap on K_{d,d}. A negative answer is already implicit in the source's Theorems 7 and 10, and the robust-index values d−2 (regular class 1) and 2k−1 (K_{2k+1}) are in its Theorem 10. Companion: union coefficient 2k+1 improved to k (Problem 3(i)), sharp for k = 2, 3."
- Rank 125 looks slightly high: the headline negative answer follows from the source's own bounds; the new content is a short line-graph formula and the union improvement.
