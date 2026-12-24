---
id: Wave 47.5
rank: 197
path: self-posed/wave-47-5-grouping-one-scattered-symbol/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — unrestricted arbitrary-swap grouping hardness via Amir et al. (SICOMP 2009) interchange distance + open-math-agents Lean padding (PR #178043, commit 3 Dec 2026); adjacent-swap grouping NP-complete (Howell 1977 / Wong–Reingold 1991); one-scattered-symbol restriction has no earlier match
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The 3-PARTITION reduction proving NP-completeness of arbitrary-swap grouping with a single scattered symbol is correct, and the fixed-alphabet FPT algorithm is a routine consequence of the interchange-distance cycle formula and Lenstra; a wrong Garey–Johnson theorem number was fixed and credits were dated.
---

## 1. Statement reviewed

GROUPING(s, k): can word s be made grouped (each letter in one block) by ≤ k arbitrary
two-position swaps? (i) NP-complete, strongly, even when all letters but one are already in one
block; (ii) computable in f(M)·poly(N) for M letters. Self-posed follow-up to MO 358849 (DSM,
2020; fetched via API; three answers, none on complexity): the question asks for the minimum number
of swaps and whether its complexity "in terms of the length of the string and the size of character
set" is known. Header now has a Scope & Prior-Work Credit line and a Statement paragraph.

## 2. Correctness

Read in full: the reduction both ways and NP membership.
Word X₁^{a₁}…X_{3m}^{a_{3m}} F^L G₀^H G₁^H F^B G₂^H F^B … G_m^H F^B, L = T+1, H = L+T = #F.
Forward: T swaps item↔bin filler; staging + core = F^H ✓. Converse: the final F-block (length H)
meets the core (otherwise ≥ T+1 core positions lose F, one per swap) ✓; it cannot also meet a bin
(would contain G₀^H and G₁^H) ✓; so all T bin fillers leave the bins, forcing every swap to be
(bin F) ↔ (non-F outside the bins) and core positions untouched ✓; the block contains the core and
extends T further; if it reached into G₀, a displaced G₀ sits in a bin right of the intact G₁^H
while other G₀ copies stay left ✓; hence block = staging + core, guards unchanged, each X_i block
lies in a single bin (bins separated by guards), sums B, three per bin by B/4 < a_i < B/2 ✓.
Polynomial size for unary instances ✓. FPT part read for coherence: distance to a fixed target =
D − C_max (Amir et al.'s cycle formula), maximized by a fixed-dimension ILP over simple-cycle types
(Lenstra), times M! orders ✓. No error.

## 3. Edge cases and hypotheses

T < H ensures the F block cannot reach G₁ ✓. The 3-PARTITION form needs B/4 < a_i < B/2 (standard,
strong sense) ✓. k is part of the input (decision version) ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Garey–Johnson 1979, 3-PARTITION strongly NP-complete | source problem | entry said Thm 4.3; arXiv:1507.02955 (opened) cites G&J Thm 4.3 = 4-PARTITION and Thm 4.4 = 4-PARTITION→3-PARTITION; corrected to Thm 4.4; link to an unofficial PDF of the book removed |
| Amir–Hartman–Kapah–Levy–Porat, SICOMP 39 (2009) 1444–1461 | interchange cycle formula; NP-hardness of fixed-target distance | Crossref metadata and abstract |
| Lenstra, Math. Oper. Res. 8 (1983) 538 | fixed-dimension ILP | Crossref metadata |
| Arrighi–Fernau–de Oliveira Oliveira–Wolf, FSTTCS 2020 | adjacent-swap variant (context) | Dagstuhl page metadata ("Width Notions for Ordering-Related Problems") |
| Howell 1977 via Wong–Reingold, Algorithmica 1991 (added) | adjacent-swap grouping NP-complete (context) | Crossref reference list of Wong–Reingold; Howell's manuscript not seen |
| open-math-agents mo-358849, PR #178043 | unrestricted hardness (credited, not used) | Left to Solve page; PR head fetched by git; proof file added in commit 829c5df (2026-12-03 02:53 UTC); statement of `part2` read (padded word on m(3n+1) cells grouped within k swaps ⇔ Within s t k); definitions not read |

## 5. Prior work

arXiv: `abs:swaps AND abs:grouped` (noise), `abs:"interchange distance"` (4, unrelated to grouping),
`abs:"swap" AND abs:"contiguous blocks" AND abs:NP` (0). Zenodo: `358849` (0 relevant),
`"minimum number of swaps" grouped`, `grouping swaps "scattered symbol"` (noise). Web searches:
"grouping by swapping" leads to Howell 1977 / Wong–Reingold 1991 (adjacent swaps) and colored
token swapping (graph-constrained); nothing on a single scattered symbol. Classification
NEW-EXTENSION: unrestricted hardness is a consequence of Amir et al. via the Dec 3 Lean padding
(the entry already disclaimed it); the restriction is not found elsewhere; the FPT statement is
routine.

## 6. Reproducibility

`python3 checks/check-grouping-one-scattered.py` from the entry directory: exit 0, 0.06 s, "3279
exact word distances agree with BFS; one feasible and one infeasible packing checked." (matches
baseline). It tests the distance formula for words of length ≤ 7 over 3 letters and the forward
direction of the reduction on one instance; the converse is not tested (and needs no
computation). SANITY-ONLY. Reproducibility section added.

## 7. Changes made

- f91b5b4 [Wave 47.5] Add statement and credits, fix the Garey-Johnson theorem number, add replay section
- 3df6e1a [Wave 47.5] Soften a description of the Lean padding reduction

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column (currently empty): "Unrestricted NP-hardness: Amir-Hartman-Kapah-Levy-Porat (SICOMP 2009) interchange distance plus the open-math-agents Lean padding for mo-358849 (PR #178043, 3 Dec 2026). Adjacent-swap grouping: Howell 1977 (via Wong-Reingold 1991). New: hardness with one scattered symbol; FPT in alphabet size is routine."
- Rank 197 reasonable.
