---
id: Wave 12.8
rank: 158
path: results/enumerative-combinatorics/wave-12-8-linear-lis-tail/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — leading term conjectured by Kotesovec (OEIS A269021, 2016); hook factor Clifford–Clifford arXiv:2606.02263 Lemma 6.5; Kauers–Wang arXiv:2609.02220 give recurrences only
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The uniform two-term asymptotic T(N,L) = binom(N,L)² m! e^{−2m/L}[1 + 2m/L² − m²/L³ + O_ε(N^{−2})] in the linear range, and hence Kotesovec's A269021 asymptotic with factor 1 + 3/(4n), is correct (expansion recomputed; numerics agree); edits add a prior-work section with exact credits.
---

## 1. Statement reviewed

T(N,L) = #{π ∈ S_N : LIS(π) ≥ L}, m = N − L. For fixed ε > 0, uniformly for εN ≤ L, m ≤
(1−ε)N: T(N,L) = binom(N,L)² m! e^{−2m/L}[1 + 2m/L² − m²/L³ + O_ε(N^{−2})]; in particular
T(2n,n) = 16^n (n−1)!/(πe²)·[1 + 3/(4n) + O(n^{−2})]. Source: OEIS A269021 (opened, JSON,
revision 32 of 7 Sep 2026): formula "a(n) ~ 16^n * (n-1)! / (Pi * exp(2)). - Vaclav Kotesovec,
Mar 27 2016" (no proof). The entry proves this conjecture and strengthens it; the header scope
is accurate. The editorial note (apply the exact-length estimate at L+1 with ε/2) is correct and
needed.

## 2. Correctness

Targeted read of the whole file; checked in full: the content-product form of the first-row
hook ratio (telescoping per column; equals Clifford–Clifford's a_L(μ)); exponential smallness
of width/height > K√m + 1 for K > e (union bound (e²m/k²)^k); Taylor expansion of
log(1−c/L) − log(1−(c−1)/L) to order 4 — the four displayed coefficients recomputed; remainder
Σ(1+|c|)^4/L^5 = O(m³/L^5) = O_ε(N^{−2}) on the typical event; E C_1 = E C_3 = 0 (conjugation),
E C_1² = E C_2 = binom(m,2) (normalized regular trace of (Σ transpositions)² and Σ_b J_b²);
E δ = m/L² − m(m−1)/L³ + O(N^{−2}) (the 2m/(3L³) and L^{−4} terms are O(N^{−2})); δ =
−2C_1/L² + O(N^{−1}), E δ² = O(N^{−2}), sup|δ| = O(N^{−1/2}), E|δ|³ = O(N^{−5/2}); the tail step
(B_{j+1}/B_j = (N−j)/(j+1)², the L+1 term contributes m/L² + O(N^{−2}), the exponent shift is
O(1/N)); half-length Stirling (binom(2n,n)² n! = 16^n (n−1)!/π·(1 − 1/(4n) + …), times 1 + 1/n).
Numerical sanity (scratch, not bundled): A269021 b-file n ≤ 41 gives n(a(n)πe²/(16^n(n−1)!) − 1)
= 1.211, 0.976, 0.898, 0.860, 0.858 at n = 10, 20, 30, 40, 41, i.e. 3/4 + ≈4.4/n; exact
hook-length sums for (N,L) = (30,10), (36,12), (48,16), (60,20) give N²·(error) = 148, 138, 125,
117 and for (40,20), (60,30), (48,32) give 19.2, 18.8, 3.4 — bounded, as O_ε(N^{−2}) requires.
No error found.

## 3. Edge cases and hypotheses

Uniformity needs both L ≥ εN (so that c/L is small on the typical event) and m ≥ εN (only to
make the Taylor remainder and tail bounds uniform; the formula degenerates gracefully). The
ε/2 adjustment for L+1 requires N ≥ 2/ε. μ_1 > L contributes zero (R_L := 0) and lies in the
atypical event.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| OEIS A269021 | the conjecture | opened (JSON + b-file) |
| Kauers–Wang, arXiv:2609.02220 | context (recurrences; no asymptotics) | PDF opened, §1 read |
| Clifford–Clifford, arXiv:2606.02263 §6.3 | hook factor (Lemma 6.5), constant lower bound (Lemma 6.8), first-row tail (Lemma 6.7) | PDF opened, §6.3 read |
| Collins–Matsumoto–Novak, Notices AMS 69(5) (2022), DOI 10.1090/noti2474 | JM content eigenvalues (standard) | metadata via Crossref |
| Kauers–Koutschan, arXiv:2303.02793, Conj. 17 (added) | context | cited via Kauers–Wang and OEIS |

## 5. Prior work

Zenodo API (newest first): `A269021` (0), `"increasing subsequence of length n"` (0),
`title:("longest increasing subsequence")` (5: He 25038350 minimum first label, He 25038079
wreath permutations, Correia 25023240 log-concavity for skew-merged, Papadimitriou, Finks
18502790 sampling pipeline — description read: samplers/counting oracles, no asymptotics),
`title:(increasing AND subsequence AND tail)` (0), free-text `"longest increasing subsequence"
asymptotic permutations length 2n`, `Kotesovec conjecture increasing subsequence`, `"Kauers"
"Wang" increasing subsequences` (noise). arXiv API by date: `abs:"long increasing subsequence"
AND abs:permutations`, `abs:"permutations with a long increasing subsequence"` (Kauers–Wang
only), `abs:A269021` (0), `ti:"increasing subsequences" AND abs:"first row" AND abs:Plancherel`
(Clifford–Clifford), `abs:"increasing subsequence" AND abs:D-finite`, `au:Kauers AND
abs:permutations`, `abs:"Plancherel" AND abs:"contents" AND abs:"increasing subsequence"`,
`abs:"longest increasing subsequence" AND abs:"large deviation"` (7: Deuschel–Zeitouni,
Börjes–Schawe–Hartmann, Dubach, etc. — log-scale or √N-scale results, not this precise
linear-regime count). Semantic Scholar citation lookup for Kauers–Wang was rate-limited (not
completed). No earlier proof of Kotesovec's asymptotic or of the correction found.
Classification NO-EARLIER-MATCH.

## 6. Reproducibility

Pure proof; nothing bundled. Added a Reproducibility section describing the reviewer's
(unbundled) numerical comparison.

## 7. Changes made

- 686eac8 [Wave 12.8] Complete the prior-work credits and state what is new

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "Leading term conjectured by Kotesovec (OEIS A269021, 2016), proved here; hook factor = Clifford–Clifford arXiv:2606.02263 Lemma 6.5 (they give only a constant lower bound, Lemma 6.8); Kauers–Wang arXiv:2609.02220 prove recurrences (no asymptotics). Retained scope: uniform two-term linear LIS tail (2m/L^2 - m^2/L^3 + O_eps(N^-2)), and +3/(4n) in A269021." (drops the internal "[Hold resolved: Cleared]" tag).
- Rank 158: it proves a 2016 OEIS conjecture with a uniform correction; if anything the rank looks slightly low, but no change is requested.
