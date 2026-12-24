---
id: Wave 33.8
rank: 203
path: results/enumerative-combinatorics/wave-33-8-strict-alternating-doubled-multisets/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — OEIS A275801 (terms only), MO 247107 unanswered; weak-convention formulas (Stanley 2006 Thm 7.3, Gessel; A005799, A275829) count different words
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The tridiagonal recurrence / J-fraction for strict up-down words on {1,1,…,n,n} and the asymptotic a_n = 2^{-n}E_{2n}(e^{-1/2}+O(1/n)) are correct (recurrence matches the OEIS b-file to n = 70; operator conjugation checked symbolically; majorant estimate read in full); statement and credits added.
---

## 1. Statement reviewed

a_n = #words using 1..n twice each with w₁ < w₂ > w₃ < … < w_{2n} strictly (A275801). (i) a_n = b_{n,0}
for b_{n+1,j} = j(2j−1)b_{n,j−1} + 4j²b_{n,j} + (j+1)(2j+1)b_{n,j+1}; J-fraction with level weights
4j², λ_j = j²(2j−1)². (ii) a_n = 2^{−n}E_{2n}(e^{−1/2} + O(1/n)). Source MO 247107 (2016, fetched via
API; no answers, comments by Rubey and Alekseyev) asks for "any explicit formula ... or any recursion
formula". (i) is a recursion (quadratic cost); (ii) is extra. Same strict convention as the source and
A275801 ✓. Statement paragraph and scope/credit header added.

## 2. Correctness

- Recurrence: L z^{2j} = j(2j−1)z^{2j−2} + 4j²z^{2j} + (j+1)(2j+1)z^{2j+2} (sympy) ✓; recurrence agrees
  with the full OEIS b-file n ≤ 70 (campaign check) and brute force n ≤ 7 (bundled). The cut at the
  largest letter (A_i, C_i identities) and the [x_i²] extraction were read for coherence; the numerical
  agreement to n = 70 supports them.
- Asymptotic, read in full: with z = tan t, L becomes D²/2 + (tan t − sin t cos t)D + tan²t
  (sympy, on z^k, k ≤ 5) and u^{−1}(D²/2 + V)u with u = sec t·e^{−sin²t/2}, V = −sin²t cos²t/2
  (sympy residual 0) ✓. u − e^{−1/2}sec t analytic in |t| < 3π/2 (the factor e^{−sin²t/2} − e^{−1/2}
  vanishes to second order at ±π/2) ✓. Majorant: coefficients of D^dF, F = 1/(1 − t/ρ), are
  binom(j+d,d)d!ρ^{−j−d}; ratio c_{j−l}/c_j ≤ ρ^l gives V_abs D^dF ≤ B D^dF ✓; word bound
  C B^r 2^{−(n−r)}(2n−2r)!ρ^{−2n+2r} ✓; r ≤ n/2 sum ≤ e^{2Bρ²/n} − 1 = O(1/n) using
  (2n)!/(2n−2r)! ≥ n^{2r} ✓; r > n/2 bounded by (1+2Bρ²)^n n!/(2n)! ✓. E_{2n} ~ 2(2n)!ρ^{−2n−1}·(…)
  makes the scale 2^{−n}(2n)!ρ^{−2n} comparable to 2^{−n}E_{2n} ✓.
- Numerics: n(a_n2^n/E_{2n} − e^{−1/2}) ≈ −0.0467 stable for n = 20..150, consistent with O(1/n).
No error.

## 3. Edge cases and hypotheses

a_0 = 1, a_1 = 0 (11 is not strict) ✓. The "probability of strictness" remark (2^n lifts per strict
word, collapse of a uniform alternating permutation of [2n]) is correct.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 247107 | question | opened (StackExchange API) |
| OEIS A275801 (+ b-file), A275784, A005799, A275829 | terms; distinguishing weak variants | A275801/A275784 entries opened; b-file downloaded |
| Stanley, arXiv:math/0603520 §7 (added) | weak-convention multiset formula (context) | PDF §7 read: (A,B)-alternating allows equal neighbours |
| Left to Solve mo-247107 | prior formal target (memoized enumeration) | page opened (WebFetch) |
| Goulden–Jackson Exer. 4.2.2(b), Gessel dfin pp. 265–266 | context | not opened; known only through Stanley §7 and Rubey's MO comment |

## 5. Prior work

OEIS: A275801 has no formula, recurrence or asymptotic (last edit Jun 2026); A275784 (column k = 2)
only a Maple/Mathematica enumeration. arXiv: `abs:alternating AND abs:multiset AND abs:permutations`
(8; only Stanley math/0603520 relevant, weak convention), `abs:"up-down" AND abs:multiset` (0),
`all:A275801` (0), `abs:"alternating permutations" AND abs:"continued fraction"` (4; cycle-alternating
etc., unrelated). Zenodo: `247107`, `A275801`, `"alternating permutations" multiset`,
`"updown sequences"`, `alternating "doubled multiset"`, bestmatch phrase queries — nothing relevant.
Residual risk: Goulden–Jackson's exercise (multisets with multiplicities 1 and 2) was not opened;
Stanley groups it with Gessel's weak-convention results. Classification NO-EARLIER-MATCH.

## 6. Reproducibility

`python3 checks/check_strict_alternating_doubled.py` from the entry directory: exit 0, 0.05 s, output
as recorded in the new Reproducibility section (matches baseline). The brute force is an independent
memoized enumeration of strict up-down multiset words. SANITY-ONLY. Campaign-only checks (not
bundled): b-file comparison n ≤ 70 and sympy verification of the operator identities.

## 7. Changes made

- 5838e78 [Wave 33.8] Add statement, scope and credit lines, prior-work section and replay notes

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column (currently empty): "Terms: Rubey, Alekseyev (OEIS A275801). Weak-convention multiset formulas (Stanley 2006 Thm 7.3; Gessel; A005799, A275829) count different words."
- Rank 203: a clean full answer with an asymptotic; could move up modestly.
