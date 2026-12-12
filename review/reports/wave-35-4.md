---
id: Wave 35.4
rank: 155
path: bijections-and-methods/wave-35-4-circular-adjacent-swap-distance/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — Jerrum 1985 (polynomial algorithm, width-n characterization; O(n²) per Nozaki–Wasa–Yamanaka); adds O(n log n) for both versions and a proof of the MO 290208 shortest-arc rule
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The O(n log n) histogram sweep for the minimum number of cyclically adjacent swaps (free rotation and fixed target) and the proof of Riazanov's shortest-arc rule are correct; edits add FindStat St001078, the full Jerrum reference, Shi's formula and the source of the width bound, plus a replay section.
---

## 1. Statement reviewed

For a permutation p of {0,…,n−1}, the minimum number of swaps of cyclically adjacent positions
transforming p into the identity (fixed target), or into some rotation of it (free rotation), is
computable in O(n log n) time and O(n) space; moreover, at a free-rotation optimum all
displacements lie strictly within n/2 of the rotation, which proves the asker's shortest-arc
algorithm. Source: MO 290208 (A. Riazanov, 8 Jan 2018; fetched via StackExchange API; no
answers, 8 comments): minimum number of σ = (1 2) in a word in σ, ρ representing π, with the
reduction to cyclically adjacent transpositions and a conjectured algorithm ("works correctly
for all permutations with n ≤ 10 … but I have no clue why it does"), and "Is this problem
well-known?". The entry's reduction (conjugates ρ^{-i}σρ^i give all cyclically adjacent
transpositions; rotations collect at one end) matches the question and M. Rubey's comment that
⟨ρ⟩π suffices. The entry answers the "why" (proof of the rule) and adds a fast algorithm; the
scope line overstated nothing but omitted the shortest-arc proof and the fixed-target case; rewritten.

## 2. Correctness

Targeted read of the whole file; checked in full: integrality of the mean; Shi's formula
L(F) and its use for a fixed lift; reduction of free rotation to subtracting the integer mean;
the sweep covers every lift of width ≤ n including ties (Jerrum's width bound, as stated in
van Zuylen et al. Thm 4); initial score = ordinary inversions + #{F_j > F_i + n} (index order
automatic from width < n); B = a − c from the two expressions of ΣF_j; the per-index update
(sign table for j < i and j > i; index inequalities forced by the window [c, c+n); range-count
difference i − B, minus tied group members, = ℓ_i − B; hence w_i = n − k − 2(a − c));
within-group pairs t(k − t); concavity ⇒ only full-group states for free rotation; fixed target
⇒ exactly (−q) mod n raised indices, any subset of the partial group; shortest-arc bounds
a − m ≤ (n − k_m)/2 and M − a ≤ (n − k_M)/2 from optimality of the neighbouring states, so
|x_i − a| ≤ (n−1)/2, and unnormalized MO candidates cannot undercut the optimum. Complexity:
Fenwick initialization O(n log n), sweep O(n). No error found.

## 3. Edge cases and hypotheses

n ≤ 2 (handled separately in the code; the proof's formulas also hold); empty residue groups;
q = 0 for the fixed target (raise none or all); even n (no half-turn tie at an optimum, so the
asker's rule "> n/2" is unambiguous at the optimal rotation). The theorem is about the distance
value, not printing a swap sequence (stated).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 290208 and comments | question, conjectured rule | opened (StackExchange API) |
| FindStat St001078 / St001076 (added) | the cost as a statistic | page opened: definition, MO reference, GAP code, created 8 Jan 2018 |
| Jerrum, TCS 36 (1985) 265–289, Cor. 3.7, Thm 3.9 | optimum with width ≤ n; polynomial solvability | metadata via Crossref; statement via van Zuylen et al. (could not open Elsevier full text) |
| van Zuylen–Bieron–Schalekamp–Yu, arXiv:1402.4867, Thm 4 | width condition (Jerrum) | opened, Thm 4 read: "minimum length iff each pair swapped at most once and d(i) − d(j) ≤ n" |
| Shi's affine length formula (Björner–Brenti GTM 231, §8.3) (added) | L(F) | standard; book not opened; formula re-derived in the file |
| Nozaki–Wasa–Yamanaka, arXiv:2405.16408 | context (O(n²) via Jerrum) | opened, introduction read |
| Adin–Alon–Roichman, arXiv:2502.14398 | context (free-rotation diameter) | opened, introduction read |
| CayleyPy-4, arXiv:2603.22195 §6.1 | context only | abstract only; §6.1 not checked |

Original scope line (replaced): "O(n log n) exact distance algorithm with rotation (solvability
and diameter are prior)." The original "Scope, prior art, and verification" text is kept under
the new heading, with an added paragraph.

## 5. Prior work

arXiv API by date: `abs:"cyclic ladder lotteries"`/`lottery` (only Nozaki–Wasa–Yamanaka),
`abs:"circular" AND abs:"adjacent swaps" AND abs:sort` (0), `abs:"cyclic adjacent
transpositions"` (4: Gray codes, cutoff of the shuffle, automorphisms — none on distance
algorithms), `abs:"affine inversions" AND abs:algorithm`, `abs:"circular bubble sort"`,
`abs:"affine symmetric group" AND abs:length AND abs:algorithm`, `abs:"LRX" AND abs:Cayley` (0 or
unrelated), `abs:"adjacent transpositions" AND abs:circular AND abs:permutation` (van Zuylen et al.,
Facet-Hamiltonicity), `abs:"token swapping" AND abs:cycle` (3; qubit routing, graph classes,
hardness on trees — none with an O(n log n) cycle algorithm), `abs:"modified bubble-sort graph"`.
Zenodo API: `290208` (unrelated record), `"fundamental transposition"`, `St001078`, `"cyclic
ladder lotteries"`, `title:(circular AND swap)`, `title:(cyclic AND adjacent AND transpositions)`,
`title:(sorting AND circle)` (0 each), `title:(adjacent AND swaps)` (1, unrelated),
`title:(adjacent AND transpositions)` (Moreno-Mejía et al., conjugating full cycles — different
problem), `title:(transposition AND "long cycle")` (Shmalo, generation question — different),
free-text `"cyclic adjacent" swaps sorting distance`, `"circular sorting" adjacent swaps`,
`Riazanov transposition cycle` (noise). MO related questions (214359 "Diameter of the modified
bubble-sort graph") concern diameters. GitHub not reachable from this environment.
Classification NEW-EXTENSION: Jerrum gives the characterization and a polynomial (quadratic)
algorithm; the entry adds the shortest-arc proof and the O(n log n) sweep.

## 6. Reproducibility

`python3 checks/circular_swap_distance.py` → exit 0, 2.4 s (baseline 2.7 s), output as recorded.
Code read: exact BFS on the swap graph (rotation-class quotient and fixed target), the Fenwick
sweep, brute-force minimization over all width-n lifts (`slow`), and the asker's shortest-arc
rule; all comparisons are exact integers. SANITY-ONLY (the proof is complete by hand). Added a
Reproducibility section.

## 7. Changes made

- a9bd805 [Wave 35.4] Complete the prior-work credits and quote the source question
- 57dbbf4 [Wave 35.4] Document the sanity-check replay

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "Cost = FindStat St001078 (Rubey 2018, from the question). Polynomial solvability and width-n optimal displacements: Jerrum, TCS 36 (1985) (quadratic algorithm per Nozaki–Wasa–Yamanaka); affine length formula: Shi; diameters: van Zuylen et al. 2014 (fixed target), Adin–Alon–Roichman 2025 (free rotation). Retained: proof of the asker's shortest-arc rule and an O(n log n) exact distance for both versions."
- `catalog.tsv` scope / `RANKING.md` blurb: "Riazanov MO290208: proof of the asker's shortest-arc method and an O(n log n) exact distance (free rotation and fixed target) via a displacement-histogram sweep. Polynomial solvability (Jerrum 1985) and diameters were already known."
- Rank 155: consistent with an algorithmic improvement plus a proof of a stated heuristic; no change requested.
