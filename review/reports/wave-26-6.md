---
id: Wave 26.6
rank: 139
path: results/graphs-and-algorithms/wave-26-6-sharp-grundy-total-degree-bound/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — Z. He, Zenodo 25029815 (created 2026-12-10 02:26 UTC) has the same criterion, O(n(n+m)) test and certificates for Brešar–Henning–Rall Problem 1; only in the entry: component/bipartite bounds and the fixed-slack algorithm
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The minimum-degree skew-fort criterion for γ_gr^t = n − δ + 1, its linear-per-seed recognition, the component and bipartite bounds and the fixed-slack algorithm are correct; the criterion and algorithm are also in a Zenodo note created 2026-12-10 02:26 UTC, two citations were wrong (DOI and authors) and Lin's identity was uncredited.
---

## 1. Statement reviewed

For an isolate-free graph $G$: $\gamma_{\mathrm{gr}}^t(G)=n-\delta+1$ iff some minimum-degree vertex $v$ has $N(v)$ meeting every skew fort (nonempty $F$ with $|N(u)\cap F|\ne1$ for all $u$), equivalently the peeling from $V\setminus N(v)$ empties; recognizable in $O(n(n+m))$ with certificates. Further: for $\delta\ge2$ extremal graphs are connected and nonbipartite; $\gamma_{\mathrm{gr}}^t\le n-\sum_j(\delta_j-1)$ over components and $\le n-\delta_X-\delta_Y+2$ for connected bipartite graphs; for $\delta=1$ equality iff the bipartite double cover has a unique perfect matching (equivalent to source Thm 4.2, credited); for fixed $s$, $\gamma_{\mathrm{gr}}^t\ge n-\delta+1-s$ is decidable with $O(n^{s+1})$ branching nodes.

Source: Brešar–Henning–Rall, arXiv:1601.07525v1 (opened), Discrete Math. 339 (2016) 1665–1676 (Crossref). Proposition 2.4 (the bound) and §9 "Problem 1 Characterize the graphs G of order n for which γ_gr^t(G) = n − δ(G) + 1" match the entry. The entry answers with an algorithmic/obstruction characterization and says it is not a family catalogue — accurate.

## 2. Correctness

Read in full: closure of skew forts under union; footprint count forcing a minimum-degree first vertex and singleton footprints; equivalence with peeling (used witnesses have no uncovered neighbours); fort survival and the residual set being the largest fort in $V\setminus N(v)$ (order independence); $O(n+m)$ per seed with count queue and XOR accumulators; component bound (each component's first chosen vertex footprints $\ge\delta_j$); bipartite bound (first chosen vertex on each side footprints its whole neighbourhood; both sides must be chosen); $\delta=1$ double-cover argument (triangular incidence in sequence order; acyclic orientation from a unique matching); the two-triangles-plus-bridge remark (checked: $G$ has a unique perfect matching, the double cover a second one from cyclic orientations). Fixed slack: cost $h-1$ per step sums to $n-\ell$; first vertex degree $\le\delta+s$; I checked the replay claim in detail — after a free step $u$ covering $z$, every replayed action loses at most $z$ from its footprint, exactly one action (the one that had $z$) can become empty and that one had cost 0, so the cost does not increase; at most $s$ positive-cost branchings. No error found.

## 3. Edge cases and hypotheses

Isolate-free assumed throughout (as in the source). $\delta=1$: bound $=n$. Disconnected graphs handled by the component bound. $K_n$ and $2K_3+e$ (source's examples) satisfy the criterion.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Brešar–Henning–Rall, Discrete Math. 339 (2016), Prop. 2.4, Thm 4.2, §9 Problem 1 | bound, δ=1 case, question | opened and read |
| Brešar et al., *Grundy dominating sequences and zero forcing sets*, Discrete Optim. 26 (2017) 66–77 | prior forcing link (credit) | Crossref; arXiv 1702.00828 opened (no skew/total identity there). **DOI fixed**: entry had 10.1016/j.disopt.2017.08.002, which is Deniz et al., "On two extensions of equimatchable graphs"; correct DOI 10.1016/j.disopt.2017.07.001 |
| *Hypergraph burning, matchings, and zero forcing*, TCS 1056 (2025) 115529 | matching correspondence (credit) | Crossref + arXiv 2412.04389 listing. **Authors fixed**: entry said "Burgess et al."; authors are Bonato, Jones, Marbach, Mishura, Zhang |
| Lin, LAA 563 (2019) 240–254, Thm 2.2(3) $Z_-=n-\gamma_{\mathrm{gr}}^t$ (added) | equivalence with skew forcing | arXiv 1706.00798 opened (statement seen) |
| Hogben–Lin–Shader, Remark 9.63, $Z_-\ge\delta-1$ (added) | the bound in skew-forcing form | as cited in Curtis–Flagg–Hogben arXiv:2406.05509 (opened, line "It is well known that δ(G) − 1 ≤ Z−(G) [22, Remark 9.63]"); book not opened |

Original wording of the two corrected citations (kept here for restoration if needed): "[Brešar et al., Grundy dominating sequences and zero forcing sets](https://doi.org/10.1016/j.disopt.2017.08.002) and [Burgess et al., Hypergraph burning, matchings, and zero forcing](https://doi.org/10.1016/j.tcs.2025.115529)".

## 5. Prior work

arXiv API: `abs:"Grundy total domination"` (10: incl. trees/split graphs 1608.06804, Lin 1706.00798, products 1712.08780, equal γ_t 1906.12235, parameterized complexity 2508.18104, Chang 2608.27804 on grids — grepped for the bound/Problem 1: nothing), `abs:"skew zero forcing"` (12; grepped 1404.1618, 2209.09379, 2611.15741, 2612.01917 for minimum-degree equality: nothing). Zenodo API: `"Grundy total domination"` (3 hits, incl. **He 25029815**), `1601.07525` (0), `"skew zero forcing" minimum degree` (noise), `"total dominating sequence"` (He 25029815). Local He corpus: 25029815, 25034577, 25066412, 25040524, 25037303 and others on Grundy domination.

**Record named by the coordinator, He 25034577** ("Independent matching witnesses and sharp interpolation for Grundy domination", created 2026-12-10 05:46 UTC): PDF downloaded and read; it treats Problem 6 ($\gamma_{\mathrm{gr}}^t=2\gamma_{\mathrm{gr}}$) and an L-Grundy question only; no minimum degree, forts or Problem 1. Not an overlap.

**He 25029815**, "A minimum-neighbourhood test for extremal total dominating sequences", record created 2026-12-10 02:26 UTC (PDF downloaded and read, 5 pp.). Same theorem: Theorem 1 (footprint count; peeling from $V\setminus N(v)$), Theorem 2 (obstructions $|N(u)\cap F|\ne1$, order independence, union-of-obstructions formula), Proposition 4 ($O(n(n+m))$ time, $O(n+m)$ space, positive and negative certificates), Proposition 5 ($\delta\ge2$ ⇒ connected and nonbipartite). Only in He: a permanent-one certificate $\mathrm{per}\,A[W,V\setminus N(v)]=1$ for every $\delta$; the remark that for $\delta=1$ one leaf trial decides; a $K_{3,3}+ab$ example showing seed dependence; explicit credit of Lin and of $Z_-\ge\delta-1$. Only in the entry: the component bound $n-\sum_j(\delta_j-1)$ with equality case, the bipartite bound $n-\delta_X-\delta_Y+2$, the $\delta=1$ double-cover formulation (He's general certificate specialises to a closely related statement), and the fixed-slack algorithm. Created 02:26 UTC on 10 Dec, before this collection's public release (07:26 UTC) and after 2 Dec: **PARALLEL-WORK**.

## 6. Reproducibility

`python3 checks/check_sharp_grundy_degree.py` → exit 0, 0.8 s, `28263 labeled isolate-free graphs, exact optima vs criteria at slack 0,1,2` (matches baseline). Code read: exhaustive γ_gr^t by memoised search over covered sets; the slack test implements the greedy singleton closure and positive-cost branching exactly as in the text. SANITY-ONLY. Replay section added.

## 7. Changes made

- 03070bf [Wave 26.6] Fix two citations; credit Lin, the Z_- >= delta-1 bound and He's Zenodo note

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Problem 1 of Brešar–Henning–Rall (2016) answered by a minimum-degree skew-fort criterion with O(n(n+m)) recognition and certificates. The same criterion, algorithm and certificates are in Z. He, Zenodo 10.5281/zenodo.25029815 (created 2026-12-10 02:26 UTC). Uses Lin's identity Z_− = n − γ_gr^t (LAA 2019) and Z_− ≥ δ − 1 (Hogben–Lin–Shader). Only here: component and bipartite bounds and a fixed-slack algorithm."
- Rank 139 looks too high: the headline criterion is a short specialisation of known skew-forcing facts and is also in the Zenodo note; what remains specific is the fixed-slack algorithm and the two easy bounds.
