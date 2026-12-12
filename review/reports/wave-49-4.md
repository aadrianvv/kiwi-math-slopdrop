---
id: Wave 49.4
rank: 220
path: partials/wave-49-4-pair-labelled-graph-edge-bounds/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — improves Ravsky's MO 499653 constants 1/16 and 3/32 (2025), whose Kőnig reformulation it uses
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: (17/264 − O(1/n)) n^4 ≤ f(n) ≤ (9/128 + O(1/n)) n^4 for Wiesner's pair-labelled graph problem; I re-derived every inequality of the tournament lower bound and the clique construction and found no gap.
---

## 1. Statement reviewed

Vertices are the 2-subsets of [n], and m = ⌊(n−1)/2⌋. G is valid if, for all distinct a, b, the bipartite
nonedge graph between V_a = {ac} and V_b = {bd} (c, d ∉ {a, b}, c = d allowed) has no matching of size m.
f(n) is the minimum number of edges of a valid G. Claim: 17/264 − O(1/n) ≤ f(n)/n^4 ≤ 9/128 + O(1/n).

This matches MO 499542 (F. Wiesner, Aug 2025): "same index i" means a matching, and a_i, b_i range over
[n]∖{a, b} with repetition across the two lists allowed. The question asks to "compute or estimate" f.
The entry is a partial answer and correctly says the exact constant is open. Scope line accurate.

## 2. Correctness

Read in full and re-derived:
- **Upper bound.** For an anchor pair, every nonedge has an endpoint whose label is an edge of H, because
  labels that are H-nonedges form a clique and ac ≠ bd. Those endpoints number deg(a) + deg(b) = 2d ≤ m−1,
  so there is no m-matching ✓. The clique has binom(n,2) − nd/2 = 3n²/8 + O(n) vertices and
  9n⁴/128 + O(n³) edges ✓.
- **Lower bound, local inequalities.** δ ≥ z + st − O(1/n) (union of cover indicators) ✓. The identity
  D = s − E X + 2E[X(1−R)] ✓. E[X(1−R)] ≤ t(1−s) + O(1/n) ✓, giving D ≤ δ − z + t − 2st ✓.
  z + st − t/4 = t(1/4 − t) + z(1 − t) ≥ 0 ✓. 3z + 4st − t = t(1−4t) + (3−4t)z ≥ 0 ✓.
  Hence t ≤ 4δ and D ≤ 3δ (+O(1/n)) ✓.
- **Lower bound, global step.** Pr(a→b→c) ≥ 1/6 (Hamiltonian path in any 3-tournament) ✓. The same
  X(ac, bd) is the nonadjacency compared in pair (a,b), with winner a and member ac, and in pair (b,c),
  with winner b and member bd ✓. Given a, b, c, the disagreement of the two indicators is
  ≥ min(s_bc, 1−s_bc) − O(1/n) = s_bc − O(1/n) ✓. E[1_{a→b}D_ab] + E[1_{b→c}D_bc] = E[D] by symmetry ✓.
  Dropping 1_{a→b} is legitimate because δ_bc + t_bc ≥ −O(1/n) ✓.
  The arithmetic: 1/12 ≤ 3δ̄ + ½(δ̄ + 4δ̄) = (11/2)δ̄, so δ̄ ≥ 1/66 ✓.
  The count 3·binom(n,4) ~ n⁴/8 of disjoint pair-vertex pairs, uniformly hit by ordered distinct
  quadruples, gives (1/2 + 1/66)/8 = 17/264 ✓.

No issue found. The O(1/n) terms come from excluding c = d and a from d's range, and they are uniform ✓.

## 3. Edge cases and hypotheses

The bounds are asymptotic only. They are consistent with the ILP values: n = 7 gives 138, while
(17/264)·7⁴ ≈ 155 is within the O(n³) slack. For small n, d = 0, the construction is the complete graph,
and the bound still holds. Intersecting pairs (c = d) only add edges, as the file says ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 499542 (Wiesner), answer 499653 (Ravsky) | problem; Kőnig cover reformulation; prior constants | opened via SE API, read in full |
| Kőnig's theorem | max matching = min vertex cover in bipartite graphs | standard |
| MO 499794 (follow-up, added) | credit check only | opened, read |

## 5. Prior work

Queries:
- Zenodo API: `"499542"`, `"17/264"`, `"9/128" AND graph AND matching`, `Wiesner AND graph`, `Ravsky AND edges`, `"union-closed" AND "two-subsets" AND edges`, `title:"pair-labelled"`, `description:"local nonedge"` and others: no match.
- arXiv API: `abs:"union-closed" AND abs:graph AND abs:edges AND abs:matching` and a vertex-cover/stars query: nothing relevant.
- MathOverflow: the linked questions and the asker's question list (≈ 35 union-closed questions, 2023–2026).
  Only 499794 (complement, cluster-graph version, ILP values) is related, and it contains no constant.

Ravsky's answer has 1/16 and 3/32. No work with 17/264 or 9/128 was found. Classification:
NO-EARLIER-MATCH. The entry already credits Ravsky; I made the citation precise.

## 6. Reproducibility

`python3 checks/check-pair-labelled-edge-bounds.py` from the entry directory: exit 0, 2.7 s, output
`166,649 star covers; 285 exact local matchings; scalar inequalities and all three-vertex tournaments
verified.` This matches replay-baseline.tsv. Role: sanity-only. The proof does not need it. It checks the
construction for n ≤ 100 (exact matchings for n ≤ 12) and the scalar inequalities on a rational grid.
I added a Reproducibility section to the proof file.

## 7. Changes made

- cf227a0 [Wave 49.4] Add prior-work credits and replay documentation

## 8. Open gaps and coordinator requests

No open gap.
- `catalog.tsv` credit column: "Problem and ILP values: Wiesner, MO 499542; Kőnig-cover reformulation and prior constants 1/16, 3/32: Ravsky, MO answer 499653 (2025)."
- The catalog field "Analysis, probability and optimization" is questionable. The problem is extremal graph theory (union-closed motivation), so "Graphs, algorithms and games" or extremal combinatorics fits better. This is a classification suggestion only.
- Rank 220 looks about right for an improvement of two constants on a recent MO question.
