---
id: Wave 34.7
rank: 236
path: results/enumerative-combinatorics/wave-34-7-doubly-alternating-asymptotic/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — exact g.f. is Stanley's (JCTA 2007, Thm 3.1); leading term conjectured by Stanley in MO 486548 Addendum 3; no proof found
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The number g_n of doubly alternating permutations satisfies g_n = (16/π²) n! (4/π²)^n (1 + λ^-2/(3n) + c_n/n² + O(n^-3)) with parity-dependent c_n; the tail bound and both corrections check out and were confirmed numerically to n = 161.
---

## 1. Statement reviewed

g_n = number of w ∈ S_n with w and w⁻¹ both alternating in the same convention (Stanley:
descent set {1,3,5,…}, i.e. a₁ > a₂ < a₃ …; OEIS A007999). With λ = 4/π² and δ_n = 1 for even n,
0 for odd n, the claim is
g_n = (16/π²) n! λⁿ [1 + λ⁻²/(3n) + (λ⁻²(δ_n/2 − 1/3) + λ⁻⁴/18)/n² + O(n⁻³)],
plus the remark that every fixed order of the expansion follows the same way, separately per parity.

Source: Stanley, MathOverflow 486548 (asked 2025-01-24, last edited 2025-01-28; read in full via
the Stack Exchange API). Addendum 2 gives the generating function (*) and asks for an asymptotic
formula for g(n); Addendum 3 conjectures g(n) ~ c n! (π²/4)^(-n), specifically g(n) ~ E_n²/n!,
"naturally this needs to be proved". The entry proves exactly that, with two more terms. It does not
address the main question (growth rate L of f(n)); the scope line says so. The catalog/ranking blurb
("explicit addendum asymptotic … with two correction orders; main distinct-pair problem excluded")
matches the file. No Lean badge.

## 2. Correctness

Read in full (the argument is one page):
- Coefficient extraction from Stanley's (*): with u = x U(x²), the coefficient of xⁿ in u^m is the
  y^((n−m)/2) coefficient of U^m; the even part carries (1 − x²)^(-1/2), which only matters for even n.
  The displayed finite sum is right; I recomputed g_0..g_27 from (*) with my own script and they agree
  with OEIS A007999.
- Euler asymptotic: sec + tan has residue structure 2/(π/2 − x) at π/2, removable at −π/2, next poles
  at ±3π/2, so E_m/m! = 2(2/π)^(m+1)(1 + O(3^(−m))) and p_m = E_m²/m! = (16/π²) m! λ^m (1 + O(θ^m)) ✓.
- Tail bound (the step that makes the leading term rigorous): coefficients of U(y) are 1/(2r+1) ≤ 1
  and of (1−y)^(-1/2) are C(2k,k)/4^k ≤ 1, so the j-coefficient is at most that of (1−y)^(−(m+1)),
  namely C(m+j, j) ✓. Then λ^(−2j)(m!/n!)C(m+j,j) = λ^(−2j)(n−j)!/(j! n!) and (n−j)!/n! ≤ (2/n)^j for
  j ≤ n/2 ✓. Summing over j ≥ J gives O_J(n^(−J)) uniformly ✓.
- Corrections: j = 1 coefficient (m/3 + δ/2 with m = n − 2) ✓, ratio p_{n−2}/p_n = λ⁻²/(n(n−1)) up to
  exponentially small error, giving λ⁻²/(3n) + λ⁻²(δ/2 − 1/3)/n² ✓; j = 2 coefficient m²/18 + O(m)
  from two distinct U-factors ✓, giving λ⁻⁴/(18n²) ✓.
- Independent numerical check (mpmath, 60 digits, exact g_n from my own implementation of (*)):
  n³(g_n/main − bracket) = 10.06 at n = 160 and 0.61 at n = 161, bounded and parity-dependent as
  the O(n⁻³) term should be.

## 3. Edge cases and hypotheses

Small n: the asymptotic claims nothing; the exact formula is checked for n ≤ 8 by brute force
(bundled) and n ≤ 27 against OEIS (mine). The convention (descent at position 1) matches Stanley's
S = {1,3,5,…}; the bundled brute force uses the same convention.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Stanley, Alternating permutations and symmetric functions, JCTA 114 (2007) 436–460, Thm 3.1 (arXiv:math/0603520) | exact g.f. (*) | opened arXiv v2; Theorem 3.1 read; journal data from Gessel–Zhuang's bibliography |
| Gessel–Zhuang, Two-sided permutation statistics via symmetric functions (arXiv:2306.15785), (2.2) | restatement of (*) | opened v3; (2.2) located |
| Euler-number asymptotic | p_m estimate | standard; Stanley survey arXiv:0912.4240 (1.10) opened |

## 5. Prior work

- MO 486548: question, comments and the only answer (jvvk, 2026-10-07 09:24 UTC) read; the answer
  proves L = 4 for the main question and says nothing about g(n).
- OEIS A007999 (and A332344, A332345): no asymptotic formula listed.
- Stanley's 2007 paper and 2010 survey (arXiv:0912.4240, §on doubly alternating permutations): exact
  formulas only, no asymptotic. Gessel–Zhuang: no asymptotic for doubly alternating permutations.
- arXiv API: abs:"doubly alternating" (7 hits: Baxter subclass, Snow Leopard, pattern avoidance,
  Gessel–Zhuang; none with this asymptotic), ti:"two-sided permutation statistics" (1),
  abs:"inverse descent" AND abs:alternating (2, unrelated), abs:alternating AND abs:permutations AND
  abs:inverse (53, first 15 newest checked, unrelated). Web search (1 query): nothing.
- Zenodo (sort=newest): "doubly alternating" (2: Z. He 24872123 and 24859274, created 2026-12-05, both
  on pattern-avoiding doubly alternating permutations — different problems, titles and abstracts
  checked), "486548" (0), "alternating inverse" (0), A007999 (0), doubly AND alternating AND
  permutations (3, the same two plus an unrelated one), three further phrase queries (0 or unrelated).
  review/ZENODO-OVERLAPS.md has no row for this ID.

Classification NO-EARLIER-MATCH: the leading term was conjectured (Stanley, Addendum 3, January 2025)
but no proof or correction terms were located. The exact g.f. and the Euler asymptotic are credited.

## 6. Reproducibility

`python3 results/enumerative-combinatorics/wave-34-7-doubly-alternating-asymptotic/checks/doubly_alternating.py`
— exit 0, 0.8 s; prints "Direct permutation counts agree through n=8." and the six ratio lines
(n³·residual ≈ 11.3, 0.66, 10.5, 0.63, 10.2, 0.62). The check compares g_n/p_n with the bracket, which
differs from the theorem's normalisation only by the exponentially small p_n error. SANITY-ONLY: the
proof does not use it. Added a Reproducibility paragraph to the proof file.

## 7. Changes made

- 4acdc1e [Wave 34.7] Add prior-work and reproducibility sections

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` credit column (currently empty): "Exact generating function: Stanley, JCTA 114 (2007), Thm 3.1; leading term conjectured by Stanley in MO 486548 Addendum 3. New: proof of the leading term and two correction orders."
- Rank 236 looks appropriate.
