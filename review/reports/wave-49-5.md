---
id: Wave 49.5
rank: 261
path: self-posed/wave-49-5-mallows-odd-finite-nonmonotonicity/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — large-odd-n violation implied by He–Müller–Verstraaten, RSA 2023, Thm 1.6 (file credited "He" alone; corrected)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The exact derivative −(n+1)/6 at q = 1 and the second-order large-q expansions are correct (recomputed exactly for n ≤ 8), so the Mallows fixed-point expectation is non-monotone for every odd n ≥ 3; the contribution over the cited infinite-size limits is small, and the cited paper's authorship was corrected.
---

## 1. Statement reviewed

For π ~ Mallows(n,q) (weight q^inv) and F_n(q) = E_q fix(π): F_n(1) = 1 and F_n'(1) = −(n+1)/6
for n ≥ 2; as q → ∞, F_n = 2/q − 2/q² + O_n(q^{−3}) (n even), 1 − 2/q + 4/q² + O(q^{−3})
(n = 3), 1 − 2/q + 2/q² + O_n(q^{−3}) (odd n ≥ 5). Hence for every odd n ≥ 3, F_n decreases near
q = 1, increases for large q, and has an interior minimum on (1,∞); explicitly F_3(3) = 9/13 <
5/7 = F_3(4).

Source: MathOverflow 463675 (asked 7 Feb 2024; read in full via API with both answers and all
comments). The original combinatorial conjecture was refuted by Peter Taylor (n = 4); the
asker's own answer revises it to "E(fix) increases as E(inv) decreases, for n fixed and ρ over
[−1,1]", i.e. F_n decreasing in q. The entry's theorem refutes this revised conjecture for every
odd n and is correctly labelled self-posed follow-up; it makes no claim for even n. The catalog
text ("nonmonotone expected fixed points at every odd size n ≥ 3, exact uniform-parameter
derivative and second-order reversal expansion. Existential refutation already implied by He")
matches the file except the attribution (see §8). No Lean badge.

## 2. Correctness

Read in full. Covariance at q = 1: conditional on π(i) = i, non-mixed inversions average
(n−1)(n−2)/4 and the 2(i−1)(n−i) crossing arrows each have probability 1/(n−1); Σ(i−1)(n−i) =
C(n,3); result −(n+1)/6 ✓. Large q: σ = w0∘π has weight x^{inv σ}; inversion-1 and -2 permutations
correctly listed (adjacent transpositions; disjoint pairs; two 3-cycles per consecutive triple);
the counts of fixed points of π (σ(i) = n+1−i) at orders x, x² for even n (2 and 2n−4) and odd
n ≥ 5 (A_n − Z_n = −2x − (2n−4)x² + …) ✓; division by Z_n = 1 + (n−1)x + … ✓. Transfer from q to
E_q inv uses d E inv / d log q = Var inv > 0 ✓.

Exact recomputation (scratch, sympy, all of S_n for 2 ≤ n ≤ 8): F_n(1) = 1 and F_n'(1) =
−(n+1)/6 for every n; x-expansions 2x − 2x² (+2x³) for n = 2, 1 − 2x + 4x² − 2x³ for n = 3,
1 − 2x + 2x² + … for n = 5, 7, and 2x − 2x² for n = 4, 6, 8 ✓; F_3 = (q² − q + 3)/(q² + q + 1),
F_3(3) = 9/13, F_3(4) = 5/7 ✓; the n = 3 fraction in x given in the file equals this after
cancelling (1+x) ✓. The derivative has exactly one zero in q > 1 for n = 3, 5, 7 (at 2.732,
2.475, 2.278) and none for n = 4, 6, 8.

## 3. Edge cases and hypotheses

n = 2 (formula 2x/(1+x)) and n = 3 handled separately ✓. Only q ∈ (1,∞) is discussed; that
suffices for the refutation.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MathOverflow 463675 | question and revised conjecture | read via API |
| He, Müller, Verstraaten, RSA 63 (2023) 1054–1099, arXiv:2201.11610, Thm 1.6 | context (infinite-size limits) | arXiv PDF opened, Thm 1.6 read; journal data from Crossref |
| Pinsky, arXiv:2505.02058 (4 May 2025) | context (Taylor's formula) | abstract read |

The file attributed the RSA paper to "He" alone; Crossref and the arXiv PDF list Jimmy He,
Tobias Müller and Teun W. Verstraaten. Corrected in two places; the DOI was right.

## 5. Prior work

Queries: arXiv search `Mallows fixed points`, `Mallows permutations cycles`, `Mallows fixed points
monotone`, `fixed points and inversions` (found 2201.11610, 1601.06991 Gladkich–Peled, 1509.04552
Mukherjee, 2112.09789, 2312.15833; none gives finite-n monotonicity or large-q expansions of
E fix); Zenodo `"463675"`, `Mallows AND "fixed points"`, `Mallows AND fixed AND inversions AND
monotone`, `"Relationship between fixed points and inversions"` (0 hits), `title:Mallows` (10 hits;
24807428 "Ewens and Mallows limits of the fixed-point forest", created 2026-12-04, concerns a
different object; 25035461 on 321-avoidance; none relevant). ZENODO-OVERLAPS.md has no row for
Wave 49.5.

Classification NEW-EXTENSION: the violation for all large odd n follows from HMV Theorem 1.6
(2022/2023); the entry adds the finite proof for every odd n ≥ 3, the exact derivative at q = 1
(also derivable from Pinsky's exact conditional means) and the second-order expansions. Since a
single n (n = 3) already refutes the conjecture, the added value is small; rank 261 is consistent
with that.

## 6. Reproducibility

No bundled check (⬜) and none needed: the proof is by hand and the decisive n = 3 example is a
one-line rational-function evaluation. My exact recomputation is described in §2 and recorded in
the file's new prior-work section.

## 7. Changes made

- e1e7eb0 [Wave 49.5] Correct the authorship of the Mallows cycles paper and add prior-work section
- [Wave 49.5] Add review report (this file)

## 8. Open gaps and coordinator requests

None open. `catalog.tsv` and `RANKING.md` blurb: replace "Existential refutation already implied
by He." with "Existential refutation already implied by He–Müller–Verstraaten (RSA 2023, Thm
1.6)." Credit column (currently empty): "Infinite-size odd/even limits: He–Müller–Verstraaten,
RSA 63 (2023), Thm 1.6; new: finite proof for every odd n ≥ 3 and second-order large-q
expansions."
