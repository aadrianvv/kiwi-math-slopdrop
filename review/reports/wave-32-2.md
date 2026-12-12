---
id: Wave 32.2
rank: 191
path: results/enumerative-combinatorics/wave-32-2-sparse-crossword-rooks-supercritical/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — extends A. C. Li, Zenodo 22554171 (created 2026-09-06; sandwich e^{±Ck²/n}, −27/50 at k/√n→λ) to a uniform expansion for k ≤ cn; n≪k≪n² and later sections have no earlier match
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The uniform second-order log-mean for 1≤k≤cn (coefficient −27/50 due to Li), the cubic coefficient (computer count 13140, replayed) and log M ~ k log(n²/k) for n≪k≪n² are correct as far as checked; scope line and credits rewritten to list every proved clause and Li's exact theorems.
---

## 1. Statement reviewed

$`M(n,k)`$ = mean number of complete rook placements on a uniformly random $`n\times n`$ crossword
grid with $`k`$ black cells; $`T=\binom{n^2}{k}M`$; $`A(n,k)`$ = number of ASMs with $`k`$ entries −1.
Claims: (1) ∃ absolute c: uniformly in 1 ≤ k ≤ cn,
log(M/(n!(n/36)^k)) = −27k²/(50n) + O(k/n + k²/n^{3/2} + k³/n²), same for A normalized by
n!n^{3k}/(36^k k!); (2) third order, cubic coefficient 9279/61250, error O(k/n + k²/n^{3/2} + k⁴/n³);
(3) variational rate for k/n → λ ∈ (0,c); (4) log M ~ k log(n²/k) for n ≪ k ≪ n²;
(5) log M = (n+k) log n + O(n) for k = Θ(n); (6) existence of n^{-2} log M → s(ρ) − H(ρ), s a
concave majorant of finite data (no evaluation).

Source: Lewis–Won, arXiv:2609.03081v1 (2 Sep 2026), §4.3 (PDF opened). Question 4.3 asks for the
fraction of grids admitting a placement and the expected number; the following paragraph asks
"What is the average number of rook placements in this regime [k = o(n)]? What can be said when
n ≪ k ≪ n² or when k = Θ(n²)?" (1)–(3) address the k = o(n) clause beyond k = o(√n); (4) answers
n ≪ k ≪ n² on the log scale; (6) is a partial answer for k = Θ(n²). The existence-fraction part
of Q4.3 is not addressed (Li's Prop. 5.3/5.4 address it partially). The old scope line called
√n ≪ k ≪ n "intermediate density" while the title and catalog headline use it for n ≪ k ≪ n²;
rewritten to list each clause. A summary-of-claims section with the source quote was added.

## 2. Correctness

Read in full: the upper-bound assembly (deficit identity D = h−1+ℓ+δ/2, spanning-tree bound,
(n)_S/(n)_{3k} ≤ N^{−ΣD}, the four exponent classes), the matching-partition lower bound, the
third-order assembly and free-energy expansion, and the n ≪ k ≪ n² upper and lower bounds.
Recomputed:
- −27/50 = γ − 9/2 with γ = (44/120²)/(1/36)² = 99/25; ratio of j-double assemblies to T₀ =
  (k)_{2j}γ^j/j!·(n)_{3k−j}/(n)_{3k} ≥ (k)_{2j}(γ/n)^j/j!, equal to the matching polynomial with
  edge weight 2γ/n; recurrence gives log Z_k = γk(k−1)/n + O(k³/n²) (needs kw ≤ 2γc small: holds).
- Normalization T₀/binom(n²,k) = n!(n/36)^k·(n)_{3k}/n^{3k}·n^{2k}/(n²)_k; log (n)_{3k}/n^{3k} =
  −9k²/(2n) − 9k³/(2n²) + O(k/n + k⁴/n³) ✓.
- h ≥ 3 sum: Σ_h C^h k^h N^{1−h} = O(k³/n²) for c small. Bounding (k)_H by k^H is applied after
  restricting to component types with h ≤ k (lists containing h > k have (k)_H = 0), so the
  exp(Ch²/N) ≤ C'^h step is legitimate; the text's "since h ≤ k" is read in this sense.
- Cubic coefficient: Σ log R_i with log R_i = A_i + B_i − A_iA_{i−1} − A_i²/2 + O(i³/n³) gives
  ηk³/N² − 2γ²k³/N² (the 2γ² = 4γ²(1/3+1/6)); γk²/(n−3k) contributes 3γ; total
  3γ + η − 2γ² − 9/2 = 9279/61250 (checked exactly, also asserted in the script). Jensen step for
  the lower bound: E[D(D+1)]/N = O(k²/n² + k⁴/n³) from the marking bounds ✓.
- n ≪ k ≪ n²: upper bound ((n²−k)/w)^w with w ≤ n+k < n²/e ✓. Lower bound: inflated diamond ASM
  (a = t² interior, pairwise non-adjacent −1s; m + a positives) gives (s!)^a black sets × (s!)^{m+a}
  placements; word structure of the inflation checked (one fine black per fine row/column of a black
  block, so fine words are copies of macro words). Remainder r = k − t²s ≤ n + kq/n + 4(k/n)² = o(k)
  recomputed; 16√r ≤ q; greedy square filler bound ✓. log T ≥ (2+o(1))k log(n²/k), minus
  log binom(n²,k) ~ k log(n²/k) ✓.
- k = Θ(n): bookkeeping (m+2a)log s! + log v! = (n+2k) log n + O(n) ✓.
Read for coherence only: the irregular-single boundary suppression (C/n)^δ (plausible; relies on
the uniform-allocation description), the small-linear tilt/Poisson argument (§3), and the dense
tiling argument (§6). The script's sympy check that the small-linear rate expands to
−27/50 x² + 9279/61250 x³ is an independent consistency check between (2) and (3). No error found.

## 3. Edge cases and hypotheses

k < n is used (every line has a white word); k = 1 gives the cross constant 1/36; equivalent
M ~ n!(n/36)^k e^{−27k²/(50n)} needs k = o(n^{2/3}) as stated. The ASM claim needs A ≤ T
(Lewis–Won Prop. 3.1 direction ASM → placement) and the lower bounds consist of ASMs ✓.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Lewis–Won, arXiv:2609.03081v1, §4.3 and Prop. 3.1 | question; ASM ↔ sparse-interior placement | PDF opened and read (§4.3, Prop. 3.1) |
| A. C. Li, Zenodo 22554171 v1 (created 2026-09-06 21:09 UTC) | Lemma 4.1 (44), the −27/50 constant, component method | PDF opened; Thms 1.1, 1.2, Lemma 4.1, §5 read |
| Cori–Duchon–Le Gac, ALEA 2010 slides (Li's [2]: Le Gac 2011 slides) | fixed-k ASM asymptotic (context) | could not access (host 503 / tunnel closed) |

## 5. Prior work

Zenodo: `"crossword grid"` (3: Li 22554171, Li 22837932 [Q on 155 placements], Ma–Zhang 25076749
created 2026-12-11 [Q4.2, which numbers count placements]), `"crossword grids"` (5, same plus
unrelated), `"Lewis and Won"` (2, same), `title:crossword` (37, puzzles), `"2609.03081"` (0),
`"alternating sign matrices" "negative entries"` (He 24981958, 2026-12-08: per-column −1 profile
counts, unrelated), `"rook placements" asymptotic black cells` (noise). Li 22554171 has one version.
arXiv API: `abs:crossword AND abs:rook` (1: the source), `abs:"alternating sign matrices" AND
abs:"negative entries"` (0). Semantic Scholar citations of 2609.03081: none. OEIS: 1,44,13140 and
44,13140: no match. Web search for crossword rook average: only the source.
Closest: Li (Sept 2026) — Thm 1.1 gives only e^{±Ck²/n} for k ≤ cn and the exact limit only for
k/√n bounded; the entry's uniform −27/50 k²/n with explicit remainder, the cubic term, the
small-linear rate, and all regimes k ≥ n are not in Li (§§1–5 read). Classification NEW-EXTENSION.

## 6. Reproducibility

`python3 checks/crossword_sparse_second_order.py` from the entry directory in a clean worktree:
exit 0, 7.3 s, output as in the new Reproducibility section (matches replay-baseline). Code read:
both 7×7 enumerators are exhaustive and exact (rational arithmetic via Fraction); the count 13140
is THEOREM-CRITICAL for the cubic coefficient only; 44 is checked by hand in the text. The last
block (skew-merged obstruction templates) is unrelated to this entry; harmless. Added a
Reproducibility section with command, dependencies, expected output and roles.

## 7. Changes made

- de2db19 [Wave 32.2] State all claims, credit Li's sparse note precisely, add replay section

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` scope column: "Lewis-Won Q4.3: uniform log-mean expansion -27k^2/(50n) for 1 <= k <= cn and cubic coefficient 9279/61250 (computer count); log M ~ k log(n^2/k) for n << k << n^2; first order at k = Theta(n); dense rate exists (not evaluated)."
- `catalog.tsv` credit column: "Extends A. C. Li, Zenodo 10.5281/zenodo.22554171 (Sept 2026): sandwich exp(+-Ck^2/n), the constant -27/50 and the limit for bounded k/sqrt(n) are Li's. ASM correspondence: Lewis-Won Prop. 3.1."
- `RANKING.md` blurb unchanged is acceptable; optional: "Mean crossword rook counts: uniform second-order sparse expansion (extending Li's bounded window) and the log asymptotic k log(n^2/k) for n << k << n^2."
- Rank 191 looks reasonable.
