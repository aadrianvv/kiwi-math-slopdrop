---
id: Wave 37.3
rank: 132
path: results/number-theory-and-additive/wave-37-3-weighted-fractional-and-nearest-sums/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — m=3 limit C(3)=ζ(2)/2 already Lean-proved at Left to Solve (2026-11-29); C_m formula is Cohen's MO conjecture; general m, K_m, parity and error bounds new
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The endpoint-subtraction argument correctly proves Cohen's C_m for all m, the K_m closed forms and the (−1)^n parity correction at divisor-error scale (O(n^{3/10}) for nearest-integer sums); the earlier Lean proof of the m=3 case, credited only in the header, is now credited in the body.
---

## 1. Statement reviewed

For fixed m ≥ 0 and n → ∞, with weights (1−k/n)^{−m} on 1 ≤ k < n at y = n/k: S_m (F = {·}),
T_m (alternating), U_m (F = ‖·‖), V_m (alternating). Claimed: S_0 = (1−γ)n + O(R), S_1 = n + O(R);
for m ≥ 2, S_m = Σ_{s=2}^{m−1} ζ(s)n^s + n log n − C_m n + O_m(R) with C_m = H_{m−2} − 1 +
(m−1)^{−1}Σ binom(m−1,s)ζ(s); U analogous with K_m and error O_m(n^{3/10}); T_m, V_m =
(−1)^n Σ_{s=1}^{m−1} η(s)n^s + error; R(n) = 1 + |Δ(n)| + |Δ(n/2)| + log n.

Source MO 481912 (Babar, Nov 2024; fetched via the Stack Exchange API: question, Cohen's answer,
one comment): asks for C(3) = ζ(2)/2, C(m) for m ≥ 3 with error O(n^{θ_m}), and the PS 2
conjecture with divisor exponent θ for all four families. The entry's reading is faithful.
It answers the S- and T-parts at the exact divisor-error scale (any admissible θ > 0), refutes
the T_m, V_m formulas for odd n, m ≥ 2 (correct: the source formulas hold only for even n), and
proves only O(n^{3/10}) for U, V (stated as such). Cohen's C_m equals the entry's C_m (checked
m = 3..6); the source's S_2 = n log n + n matches C_2 = −1. The entry's K_2, K_3, K_4 =
−0.43249, 1.95381, 4.93673 match the source's numerics −0.4324, 1.9538, 4.9367.

## 2. Correctness

Read in full: the identity G_m(x) = 1/x near x = 1 (geometric series; checked), boundedness and
O_m(log n) variation of G_m − G_0 on [1/n, 1], the transfer to S_m, T_m, the harmonic tails
n^s H^{(s)}_{n−1} and the alternating substitution j = n − k (sign (−1)^n checked), the
relation C_m = H_{m−2} − γ − h_m, the recurrence for G_{m+1} − G_m and the substitution
z = x/(1−x) giving Σ binom(m−2,s−2)ζ(s)/s, and the exponential-sum inputs: second-derivative
bound √(t/K) + K^{3/2}/√t, third-derivative bound t^{1/6}K^{1/3} + t^{−1/6}K^{7/6}, crossover
K = t^{2/5}, both dyadic sums O(t^{3/10}); above 2√t the phase derivatives (|t/u²| ≤ 1/4,
resp. 1/2 − t/u² ∈ [1/4, 1/2]) give O(1). The Fourier tail Σ h^{−2}(hn)^{3/10} converges. The
‖·‖ integrals (log(4/π), log 2, 1 − log π, D_r) were checked numerically (log(4/π) by
quadrature to 1.25·10^{−4}, the truncation tail) and through the agreement of K_2..K_4 with
the source's independent numerics. No issue found.

## 3. Edge cases and hypotheses

m = 0, 1 (empty P_m, empty alternating prefix) are handled separately and correctly; m = 2
(C_2 = −1, K_2) consistent with the source. Fixed m only (constants not uniform in m; stated).
For large h, 2√(hn) > n and the whole range is in the dyadic regime; bounds still hold.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 481912 (Babar 2024), Cohen's answer | source, C_m conjecture | opened (API: question, answer, comment) |
| Left to Solve mo-481912; open-math-agents PR 76175; `statements/mo-481912.lean` | prior Lean proof of m = 3 | page opened; raw Lean statement fetched (C(3) limit only); PR not accessible (github.com unreachable) |
| O. Robert, Indag. Math. 27 (2016) 559–589, doi:10.1016/j.indag.2015.11.009 | third-derivative test | Crossref metadata; form matches Titchmarsh Thm 5.11 |
| Alabdulmohsin, Arab. J. Math. 7 (2018) 1–8, arXiv:1701.04883 | (added) moment-type fractional-part sums | opened, Thm 3 read |

## 5. Prior work

Queries: arXiv API `abs:"fractional part" AND abs:"nearest integer" AND abs:sum`,
`abs:"fractional parts" AND abs:"divisor problem" AND abs:weighted`, `abs:"fractional part" AND
abs:"Dirichlet divisor" AND abs:sum`, `ti:"fractional part" AND ti:sums` (sorted newest first;
2026 hits 2607.20960 Fibonacci sums and 2611.40438 Möbius sums read, unrelated);
`abs:"distance to the nearest integer" AND abs:"n/k"`; MSE search "fractional part (1-k/n)";
MO linked/related questions; web searches for the weighted sum with ζ(2)/2, "open-math-agents",
"Left to Solve 481912". Finding: Left to Solve lists the m = 3 limit as solved by a Lean proof
(@xor2k, 2026-11-29) and labels it "known result … already proved in the literature" without a
reference; I could not find such a publication. The entry's header credited this, the body did
not — now credited in a new "Prior work and what is new" section. Nothing found for general m,
K_m, parity or the nearest-integer families. `NEW-EXTENSION`.

## 6. Reproducibility

`python3 checks/weighted_fractional_sums.py`: exit 0, 5.0 s (baseline 24.7 s), last line "All 168
numerical asymptotic and parity comparisons passed". Code read: exact-ish (35-digit) sums for six
n values and m ≤ 6 against the main terms; tolerance |err|/n < 0.08 is loose but printed errors
are ≤ 2.4·10^{−3}, enough to separate constants. SANITY-ONLY. Added a Reproducibility section.

## 7. Changes made

- e83aa45 [Wave 37.3] Credit the prior Lean proof of the m=3 case and the standard ingredients
- ea8fb09 [Wave 37.3] Document the sanity-check replay
- (this commit) [Wave 37.3] Add review report — campaign header line added in e83aa45

## 8. Open gaps and coordinator requests

No gaps. Shared-file requests:
- `catalog.tsv` credit column: "Credits the Left to Solve / open-math-agents Lean proof of
  C(3)=ζ(2)/2 (2026-11-29) and Cohen’s 2024 MO conjectured C_m; retained scope is the general-m
  limit (Cohen's formula), K_m, the parity correction, and the quantitative error bounds."
- Left to Solve calls the m = 3 statement a literature result without a reference; if the
  coordinator can identify it, it should be added to the entry's credit. Rank 132 looks fine.
