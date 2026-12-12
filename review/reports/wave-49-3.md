---
id: Wave 49.3
rank: 220
path: self-posed/wave-49-3-reverse-complement-window-probability/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — refines the MO 444770 answer (exponent 1 − 2^(−ℓ+o(ℓ))); reduction and transfer matrix are the thread's; LLL two-sided estimate is standard
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The distinct-window parity correction (forbidden palindrome length 2⌊k/2⌋+2) and the uniform bound |log(F_{q,L}(n)/q^n) + Mp| ≤ 8MLp² (2Lp ≤ 1/8) are correct; confirmed by brute force and by exact transfer-matrix values up to n = 3000, where the error is 1–3% of the bound.
---

## 1. Statement reviewed

(a) Binary words of length n with no two distinct overlapping length-k windows that are reverse
complements are counted by F_{2,2r}(n), r = ⌊k/2⌋ + 1 (k ≥ 3; all words for k ≤ 2); if a window
may be compared with itself, r = ⌈k/2⌉ (k ≥ 2). (b) For q ≥ 2, L ∈ {2r, 2r+1}, p = q^{−r},
M = (n − L + 1)₊, uniformly when 2Lp ≤ 1/8: |log(F_{q,L}(n)/q^n) + Mp| ≤ 8MLp²; for the
simultaneous exclusion of lengths 2r and 2r+1, M = (n−2r+1)₊ + (n−2r)₊ and bound 16M(2r+1)p²
when 4(2r+1)p ≤ 1/8. Corollaries: growth rate log q − q^{−r} + O(rq^{−2r}); Poisson limit e^{−λ}.
Source: MO 444770 (question, 16 comments and the one answer read via the API). The question
("any two arbitrary over-lapping k-substrings") most naturally means distinct windows; the thread
(Chaunier's comment, the answer) uses 2⌈k/2⌉, which also forbids a single self-reverse-complement
window. The entry states both conventions, so nothing is overclaimed. The asymptotic part is a
self-posed sharpening of the answer's estimate. No Lean badge.

## 2. Correctness

There is no computation in the proof; the verdict rests on my reading plus independent numerics.
Read in full:
- Reduction: windows at i and i+d (0 ≤ d < k) are reverse complements iff their union (length
  k + d) is an antipalindrome; antipalindromes have even length; minimal length with d ≥ 1 is
  k+1 (k odd) or k+2 (k even), i.e. 2⌊k/2⌋+2, and d = 2 < k needs k ≥ 3; longer ones contain a
  central one; flipping even positions maps even-length antipalindromes to palindromes ✓.
- Pairwise independence: two distinct reflections give edge-disjoint matchings whose union is a
  forest (alternating walks compose to a nonzero translation), so the joint probability is
  q^{−2r} = p² ✓; consecutive lengths have centres of different type ✓.
- Local-lemma estimate: x = p(1+2t), t = Dp ≤ 1/8: x(1−x)^D ≥ x(1 − Dx) = p{1 + t(1 − 4t − 4t²)}
  ≥ p ✓; upper bound Pr(A_i | B_S) ≤ p/(1−x)^{|N|} ≤ x by induction ✓; lower bound p − Σ_{j∈N}
  Pr(A_i ∩ A_j | B_F), each ≤ p²(1−x)^{−D} ≤ 1.2p² ≤ 2p² ✓; so |h − p| ≤ 2Dp² (x − p = 2Dp²
  exactly) ✓; h ≤ 1.25p ≤ 5/32 gives |log(1−h) + h| ≤ h²/(2(1−h)) ≤ 0.93p² ≤ 2p² ✓; total
  ≤ 2Mp² + 2MDp² ≤ 4MDp² ✓; a length-L interval meets 2(L−1) < 2L others ✓, two lengths
  < 4(2r+1) ✓.
Independent checks (scratch, not bundled):
- Brute force over all binary words, k ≤ 7, n ≤ 14, both conventions: the window condition count
  equals the palindrome-avoidance count with the entry's r in every case (0 mismatches).
- Exact log(F_{q,L}(n)/q^n) via transfer matrices (states = last L−1 symbols) for
  (q, L) = (2,16), (2,17), (3,10), (3,11), (20,4), (20,5), (40,2), (40,3), and the two-length
  cases (20; 4,5), (2; 20,21), at n up to 3000 (600 for the larger state spaces): all satisfy the
  hypotheses, and |log P + Mp| / bound ranged from 0.008 to 0.032. Runtime about 4 minutes.
- Small values F_{2,4}(n) = 1, 2, 4, 8, 12, 18, 26, 38, 56, 82, 120, … and F_{2,6}(n) = 1, 2, 4, 8,
  16, 32, 56, 98, 170, 294, … computed for the OEIS search.

## 3. Edge cases and hypotheses

n < L gives M = 0 and F = q^n, both sides 0 ✓. k = 1, 2 trivial ✓. q = 40, L = 2 (no equal
neighbours, F = q(q−1)^{n−1}) is a closed-form test case and is consistent ✓. The hypothesis
2Lp ≤ 1/8 excludes small r for small q (binary: r ≥ 8), so the "uniform" statement says nothing
about the binary problem for k ≤ 13; the growth-rate corollary is asymptotic in r.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 444770 thread | question, transfer-matrix route, alternate-flip reduction, coarse bounds | question, all comments and the answer read (API) |
| Rubinchik–Shur, arXiv 1505.08043 | context only | metadata (title, authors, 2015) confirmed; not read |
| Lu–Székely, arXiv 0905.3983 (added as credit) | the LLL framework | opened (read for Wave 48.3) |

## 5. Prior work

arXiv: `abs:palindrome AND abs:avoiding AND abs:words` (8, pattern/repetition papers, none
counting palindrome-free words), `abs:"palindrome-free"` (0), `abs:"antipalindrome" OR
abs:"anti-palindrome"` (21, compositions/numbers/morphic words; nothing on counting),
`abs:"reverse complement" AND abs:"binary strings"` (0), `abs:palindromes AND abs:"local lemma"`
(0), `abs:"secondary structure avoidance"` (3: SSA codes for DNA, which forbid non-overlapping
reverse-complement pairs of length m — a different constraint). OEIS: F_{2,4} terms
"12,18,26,38,…,1190" match only A245989 (ternary arrays, coincidence of terms, not the same
object); "6,9,13,19,…" (halves) hits Narayana-type sequences that differ in early terms;
F_{2,6} terms: no results. Zenodo: `"444770"` (0), `description:"reverse-complement" AND
description:binary` (5, unrelated), `description:"reverse complement" AND description:windows`
(0), `description:palindrome AND description:avoid*` (7, Lychrel/OEIS palindromic numbers),
`title:palindrome*` (70; none on avoidance counts), `description:"antipalindrome"` (2,
unrelated). Classification NO-EARLIER-MATCH; the method is the standard local-lemma two-sided
estimate, and the qualitative statement (growth ≈ log q − q^{−r}) is the expected heuristic, so
the contribution is the explicit uniform error term and the parity correction.

## 6. Reproducibility

No computation is used or bundled. The scratch checks in §2 are SANITY-ONLY; their description
was added to the proof file.

## 7. Changes made

- 06e16b1 [Wave 49.3] Add verification header, credits and reproducibility note
- [Wave 49.3] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` credit column: "MO 444770 thread: transfer-matrix route (Alekseyev), u-ū
  reduction (Chaunier), alternate-flip palindrome reduction and coarse exponent (answer by user
  1001). Two-sided local-lemma estimate in the style of Lu–Székely."
- Scope column accurate as is. Rank 220 fine.
