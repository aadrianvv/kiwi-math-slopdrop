---
id: Wave 47.4
rank: 258
path: results/posets-and-topology/wave-47-4-sparse-homology-sectors-of-torus/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — exact sector generating functions are Kac–Ward (Cimasoni–Duminil-Copin, arXiv 1209.0951, Prop. 2.1); fixed-size asymptotic not found
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The fixed-size four-sector asymptotic for mod-2 1-cycles on the n×n torus with n ≤ ℓ ≤ Cn and the exact shortest counts are correctly proved; A11(n,2n) = n·C(2n,n) − n² and the transfer recurrence were confirmed computationally, and a wrong arXiv number for the Kac–Ward citation was corrected.
---

## 1. Statement reviewed

Let A_h(n, ℓ) be the number of edge sets of the n×n square torus with ℓ edges, even degree at every
vertex and Z/2-homology h, and let m = h_x + h_y. For fixed C, uniformly in n ≤ ℓ ≤ Cn with ℓ ≥ mn
and ℓ ≡ mn (mod 2), log A_h = log((n²)^p/p!) + 2n log 2·[m = 2] + o(n), with p = ⌊(ℓ − mn)/4⌋;
otherwise A_h = 0. Corollaries: log-ratio of nontrivial to trivial counts is −(1/4) n log n + O(n)
for even n, and −(1/2) n log n + O(n) for odd n with even ℓ ≥ 2n. Exact values: A_10(n,n) = n, and
A_11(n,2n) = n·C(2n,n) − n² for n ≥ 3. An exact transfer recurrence is also given.

Source: MO 428283 (S. Dutta, 11 Aug 2022), read through the Stack Exchange API. It has no answers.
The question asks for the numbers of homologically trivial and non-trivial "cycles of length l ≥ n"
and their ratio. In a comment of 14 Aug 2022 the asker says "I'm only interested in geometric cycles
and that too over Z/2", which supports the entry's reading as even edge sets. The file states this
reading and says that no simple-cycle count is claimed. The answer covers the band
n ≤ ℓ ≤ Cn only, which the file also states. Catalog/RANKING wording ("candidate fixed-size
four-sector asymptotic through order n and shortest diagonal formula") matches the file, though
"candidate" undersells a proved statement. No Lean badge.

## 2. Correctness

Read in full: the upper bound, the lower bound and the exact formulas; the recurrence for coherence.
- Necessary conditions: lifted displacements give ℓ ≥ mn, and counting steps in each coordinate
  gives ℓ ≡ mn (mod 2) ✓.
- Decomposition bookkeeping: W − mn ≤ Δ, t ≤ Δ/2, the long-cycle total ≤ 4t + Δ ≤ 3Δ and c ≤ p all
  follow from ℓ = W + (contractible lengths) and contractible lengths ≥ 4 or ≥ 6 ✓.
- Counting: squares (n²)^{c−t}/(c−t)!; long cycles (n²)^t/t!·e^{O(Δ)} via root plus composition plus
  letters; winding cycles n^{2w}e^{O_C(n)} with w ≤ C ✓.
- Case Δ > n/√log n: p − c ≥ (Δ − 3)/4, and (p/n²)^{p−c} ≤ (C/n)^{p−c} = exp(−Ω(n√log n)) beats
  e^{O_C(n)} ✓.
- Case Δ ≤ n/√log n: C(c,t) ≤ (ec/t)^t = e^{o(n)}; the winding |a| + |b| total equals m exactly;
  axial words have ≤ Δ off-direction letters and diagonal words ≤ Δ/2 backward letters, so the
  winding entropy is e^{o(n)}, or 2^{2n+o(n)} for a diagonal winding ✓.
- Lower bound: a monotone E/N word of length 2n gives a simple cycle unless its E's (equivalently
  its N's) are cyclically contiguous, because two vertices of the lifted path within one period
  can differ only by (n,0) or (0,n). The excluded set is the 2n rotations of EⁿNⁿ ✓. The square
  padding, the 1×2 rectangle and the S,E,N detour all check out, and vertex-disjointness costs
  O_C(n) squares per step ✓.
- Ratio corollaries: p differs by about n/4 (even n) or n/2 (odd n), with log p = log n + O(1) ✓.

Computations (scratch scripts, not bundled): I wrote my own row-transfer count, independent of
the file's description apart from the seam conventions. It agrees with a brute-force Gray-code
enumeration of the whole cycle space (2^{n²+1} even edge sets: 1024 for n = 3, 131 072 for n = 4)
in every size and sector. Truncated at size 2n, it gives A_10(n,n) = A_01(n,n) = n and
A_11(n,2n) = 51, 264, 1235, 5508 for n = 3..6, equal to n·C(2n,n) − n². No nonzero count violates
ℓ ≥ mn or the parity condition up to size 2n. I did not test the o(n) asymptotic numerically; it
cannot be tested meaningfully at accessible n.

## 3. Edge cases and hypotheses

p = 0 (ℓ = mn) is consistent: log n = o(n). For n ≤ 4 the "length-4 contractible cycle is a unit square"
remark holds anyway, and the asymptotic is for n → ∞. ℓ − mn = 2 has a separate construction ✓.
The uniformity constant depends on C, and the file says so.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Cimasoni–Duminil-Copin, arXiv 1209.0951, EJP 18 (2013) no. 44, §2 Prop. 2.1 | prior exact four-sector formulas (credit only) | PDF opened; §2 read. The file linked arXiv 1101.5559, which is Cimasoni's single-author "The critical Ising model via Kac-Ward matrices"; corrected |
| MO 428283 | the question and the Z/2 clarification | read through the Stack Exchange API |

Original wording replaced: "[Cimasoni and Duminil-Copin, §2](https://arxiv.org/abs/1101.5559)
already treat the same four sectors with z as edge weight."

## 5. Prior work

Queries. Web: counts of even subgraphs of the n×n torus by size and homology class, and the Ising
high-temperature expansion at a fixed number of edges (Cimasoni–Duminil-Copin, random even graphs
(Grimmett–Janson, arXiv 0709.3039), non-backtracking walks: none gives fixed-size asymptotics).
Zenodo: `"428283"` (one unrelated 2017 fish figure), `description:("homologically") AND
description:("torus")` (unrelated), `title:(torus AND homology AND cycles)`,
`description:("square lattice torus")`, `description:("even subgraphs") AND
description:("torus")`, `description:("Kac-Ward") AND description:("torus")` (0).
ZENODO-OVERLAPS.md has no row for Wave 47.4. Classification NO-EARLIER-MATCH for the fixed-size
asymptotic and the exact shortest diagonal count (negative search). The exact generating functions
are prior and credited.

## 6. Reproducibility

No bundled computation, and the proof needs none (⬜). The file says the recurrence "and a
face-boundary enumeration agree at n = 3,4" without bundling that check. My independent check of
the same claim is described above, and I added a short paragraph listing it to the file.

## 7. Changes made

- c184861 [Wave 47.4] Correct the Kac-Ward citation and record the review checks
- [Wave 47.4] Add review report (this file)

## 8. Open gaps and coordinator requests

None open. Optional `catalog.tsv` credit text: "Exact four-sector generating functions via Kac–Ward
determinants: Cimasoni–Duminil-Copin (EJP 2013, arXiv:1209.0951, Prop. 2.1); retained scope is the
fixed-size four-sector asymptotic for n ≤ ℓ ≤ Cn and the shortest-length counts." In the scope
column, "new candidate fixed-size four-sector asymptotic" could drop "candidate", since the
asymptotic is proved. Rank 258 is reasonable for a careful but modest answer to an unanswered MO
question.
