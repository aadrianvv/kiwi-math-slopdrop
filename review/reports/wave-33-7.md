---
id: Wave 33.7
rank: 85
path: results/graphs-and-algorithms/wave-33-7-cambie-unbounded-recolouring-jump/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — open questions of Cambie–Cames van Batenburg–Cranston (EJC 2026); ingredients from Cereceda–van den Heuvel–Johnson (JGT 2011) and Bonamy et al. (2014), now credited
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The guarded-path construction correctly gives diam C_k = Θ(N) and diam C_(k+1) = Θ(N²) for every k ≥ 3, answering Q14 (yes) and Q15 (no); the 3-colour height and path-cost tools are classical and are now credited.
---

## 1. Statement reviewed

For fixed k ≥ 3 and N ≥ 3, G_N = K_{k−3} ∨ H_N, where H_N is the authors' 10-vertex split crown
(K_{4,4} minus a perfect matching with a_0 split into x_1,x_2,x_3) plus three N-vertex paths P_j
whose even vertices are joined to x_j, odd vertices to b_0, and initial vertex to a_1. Claim:
C_k(G_N) and C_{k+1}(G_N) are connected, diam C_k = Θ_k(N), diam C_{k+1} = Θ_k(N²), and the
radii have the same orders. Source: EJC 33(1) (2026) #P1.18 (published 2026-01-23), §4:
Question 14 asks, for fixed k ≥ 3, for graphs with diam C_{k+1} < ∞ and diam C_{k+1}/diam C_k → ∞;
Question 15 asks whether rad C_k ≥ rad C_{k+1} whenever both are connected. The entry answers Q14
yes and Q15 no for every k ≥ 3: exactly the source's questions, with its conventions (proper
colourings with colour set [k], single-vertex moves). I opened both the EJC PDF and arXiv v1; the
numbering in v1 is Example 15 / Questions 16–17, in the journal Example 13 / Questions 14–15,
as the entry cites. The source itself notes that a yes to Q15 would bound the ratio by 2, so the
Q15 answer is a corollary of the Q14 answer; this is now said in the Statement.

## 2. Correctness

No Lean. Read the whole argument and checked in full:
- Core adjacency (10 vertices, matches Example 13), bipartiteness of H_N, 2-degeneracy order
  (path from far end, x_j, b_1..b_3, star), hence C_4(H_N) connected (DFFV).
- Square criterion: 4-cycle weight ∈ {0,±2,±4} ∩ 3ℤ = {0}; weight is linear on the cycle space,
  so zero on all cycles; heights exist; the min-f vertex with f < g has all neighbours at f+1
  (a neighbour at f−1 would satisfy f < g since g(v) ≥ f(v)+2), raising by 2 is legal. Correct.
- Square generation of H_N: each attachment's two neighbours have a common neighbour (b_0;
  a_j for x_j; b_i with i ∈ {2,3}∖{j} for p_{j,0}; a_1 for p_{j,1}; p_{j,i−2} later). Checked all.
- Linear canonicalization for 3 colours (both guard cases, including the anchor p_0 never being
  forced), the reduction to H_3 and lifting of moves (copies independent; p_0 adjacency only at
  p_1). Linear lower bound via a fixed-point-free relabelling. Correct.
- Four colours: distinct-guard case as before; equal-guard case left-to-right fixing with
  rightward cascade, ≤ N moves per vertex, p_0 untouched. O(N²). Correct.
- Lower bound: the colouring a_i,b_i ↦ i, x_j,b_0 ↦ 0 is proper and every core vertex except
  x_j is frozen by core neighbours alone; x_j can only go to j and needs j absent from the even
  class of P_j. Potential Φ = Σ w_i s_i, w_i = min(i, N−i): each move changes Φ by ≤ 2
  (adjacent-sign swap with |w_i − w_{i+1}| ≤ 1; endpoints have weight 1); initial Φ = ⌊N²/4⌋
  (recomputed for N = 4, 5); a parity class with two colours gives paired sums alternating
  ±2/0, so prefix sums are ≤ 3 in absolute value; summation by parts gives |Φ| ≤ 4N. Correct.
- Clique lift: clique colour changes need the body 2-coloured in the remaining palette (possible
  in the connected C_3/C_4 of the body palette); hard (k+1)-colouring freezes the clique. Correct.

Issue found (expository): s_i was defined as the step "from vertex i to i+1" but summed over
i = 1..N−1 with weights min(i, N−i); with that definition the last sign does not exist and the
endpoint-weight claim fails. Re-indexed to "from vertex i−1 to i", which is what the rest of the
argument uses. Not a mathematical repair.

## 3. Edge cases and hypotheses

N ≥ 3 is needed for both unanchored parity classes to be nonempty (H_3 reduction). The quadratic
lower bound (⌊N²/4⌋ − 4N)/2 is positive only for N > 16; the theorem is asymptotic, so fine.
k = 3 uses the empty clique. Radius statements use diam/2 ≤ rad ≤ diam.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Cambie–Cames van Batenburg–Cranston, EJC 33(1) (2026) #P1.18, doi:10.37236/13788, arXiv:2412.19695 | source; Example 13 core; Q14–Q15 | opened (journal PDF and arXiv v1), §4 read |
| Cereceda–van den Heuvel–Johnson, *Finding paths between 3-colorings*, JGT 67 (2011) 69–82 (LSE-CDAM-2007-31) | (added) Thm 7 characterization (square criterion is a special case); Thm 14 quadratic path example | opened (CDAM report), Thms 7 and 14 read |
| Bonamy–Johnson–Lignos–Patel–Paulusma, J. Comb. Optim. 27 (2014) 132–143 | (added) quadratic 3-recolouring of paths | bibliographic data from the source's reference [6]; not opened |
| Dyer–Flaxman–Frieze–Vigoda (2006) / Cereceda PhD thesis (LSE 2007) Thm 2.7 | C_k connected for k ≥ degeneracy + 2 | thesis opened, Thm 2.7 read |

## 5. Prior work

Queries: arXiv API `au:Cambie AND au:Cranston`; `abs:recolouring AND abs:diameter (AND abs:additional)`;
`abs:recoloring AND abs:diameter AND abs:colors`; `abs:recoloring AND abs:diameter AND abs:monoton*`;
`abs:reconfiguration AND abs:"extra colour"/"extra color"`; `abs:"recolouring graph"/"recoloring graph" AND abs:radius`;
`all:"Sharp Bounds on Lengths of Linear Recolouring"`; web search for the question and for
citing works. Also read the same authors' later survey-type paper arXiv:2505.08020 (Reconfiguration
of List Colourings): no mention of the question. No paper answering Q14/Q15 or giving an
unbounded diam C_{k+1}/diam C_k ratio was found (the only recent hits are unrelated: linear
recolouring of degenerate chordal graphs, coloring discovery). Ingredients are classical
(height functions and quadratic path cost for 3 colours, DFFV connectivity) and are now
credited. Classification NO-EARLIER-MATCH (a negative search result).

## 6. Reproducibility

The proof uses no computation and none is bundled. Nothing to run. The Example 13 numbers (15,
17, 14) are the source's; the entry does not depend on them.

## 7. Changes made

- 7ad2fa6 [Wave 33.7] Quote Questions 14-15, credit height-function and path ingredients
- (this commit) [Wave 33.7] Add review report — campaign header line was added in 7ad2fa6

## 8. Open gaps and coordinator requests

No gaps. Shared-file requests:
- `catalog.tsv` scope/credit column: "Answers Q14 (yes) and Q15 (no) of Cambie–Cames van
  Batenburg–Cranston for every k ≥ 3; core is the authors' Example 13; the 3-colour height
  argument and quadratic path cost are classical (Cereceda–van den Heuvel–Johnson 2011, Bonamy
  et al. 2014); new: guarded-path family with diam C_k = Θ(N), diam C_(k+1) = Θ(N²)."
- Rank 85 looks reasonable: a clean answer to two explicit 2026 open questions with a short
  construction built on classical tools.
