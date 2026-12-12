---
id: Wave 55.1
rank: 90
path: results/discrete-geometry-and-tilings/wave-55-1-product-simplex-log-concavity/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Juhnke–Poullot arXiv:2504.20739 Problem 3.13 still open in v3 (Aug 2026); count from Black's thesis; Laguerre zeros and Newton classical
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The EGF of monotone path lengths on a product of simplices is a product of Laguerre polynomials L^{(1)}_{d_i−1}(−z)·z/d_i with real roots, so Newton gives log-concavity of N_m/(D)_m and strict log-concavity of N_m; correct, answering Problem 3.13; fixes were citation dating and credit.
---

## 1. Statement reviewed

For simplices of dimensions d_1,…,d_r ≥ 1, D = Σd_i, and c separating the vertices of each
factor, let N_m be the number of c-monotone source-to-sink edge paths of length m. Then
N_m/(D!/(D−m)!) is log-concave on [r, D] and N_m² > N_{m−1}N_{m+1} for r < m < D.

Source (fetched: arXiv 2504.20739 v1, v2, v3 PDFs): §3, Problem 3.13 "Is the number of
c-monotone paths on Δ_{n1} × ··· × Δ_{nr} log-concave (for c generic)?" — same number and wording
in v1–v3; v3 (11 Aug 2026) still lists it as open. The entry answers it in full. The header's
"2026 journal" is Int. Math. Res. Not. (Crossref: doi 10.1093/imrn/rnag191, Juhnke–Poullot,
published 2026-09; the OUP page returned 403, so the journal text and its problem numbering were
not checked). An intermediate edit (bfab1e0) wrongly said no journal version existed; corrected
in a follow-up commit, which now gives the arXiv history and the DOI.

## 2. Correctness

Read in full. Edges of a product of simplices change one coordinate; a monotone path projects
to an increasing chain in each factor (C(d_i−1, j−1) choices for j steps), and interleavings
contribute the multinomial, so the EGF is the product (checked). Laguerre identity
Σ_j C(d−1,j−1)z^j/j! = (z/d)L^{(1)}_{d−1}(−z) re-derived (C(d,J)J/d = C(d−1,J−1)). The
Rodrigues/orthogonality argument for s positive zeros is the standard one (boundary terms vanish
as stated). Newton's inequalities apply to the real-rooted degree-D polynomial P; coefficients
are positive exactly on [r, D] (no internal zeros), so strictness follows from the strictly
decreasing ratios D − m of the falling factorial. Two-2-simplex example (2z²+6z³+6z⁴, complex
roots) recomputed. Scratch cross-check (not bundled): brute-force path counts by DP equal the EGF
coefficients and are strictly log-concave at internal indices for 60 random products
(r ≤ 4, d_i ≤ 5).

## 3. Edge cases and hypotheses

r = 1 (single simplex: N_m = C(d−1,m−1)); d_i = 1 factors (segments; EGF factor z); 0-dimensional
factors omitted as stated. "Generic" only needs c injective on each factor's vertices.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Juhnke–Poullot, arXiv:2504.20739 v1–v3; IMRN 2026, doi 10.1093/imrn/rnag191 | Problem 3.13, two-factor formula | arXiv: opened, §3 read in v1, v2, v3; IMRN: Crossref metadata only (OUP 403) |
| Black, PhD thesis (2024), Prop. 3.2.1 / Cor. 3.2.3 | two-factor count (credit only) | not opened; as quoted by the source. Note: the source writes C(n−2,k−1)C(m−2,ℓ−k−1)C(ℓ,k) while defining Δ_d as the d-simplex, an index shift relative to the per-factor C(d−1,j−1) — recorded in the file, entry unaffected |
| Laguerre zeros, Newton's inequalities | real-rootedness, log-concavity | classical; the zeros are re-proved in the text; book locations not re-checked, so cited generically |

## 5. Prior work

Queries: arXiv API `abs:"monotone paths" AND abs:log-concave` (none), `… AND abs:unimodal` (only
the source), `… AND abs:simplices` (2411.14102, 2102.01237, 1812.07491 — titles/abstracts: other
questions), `all:Juhnke AND all:Poullot`, `abs:"monotone path" AND abs:length AND abs:polytope`
(10 titles, 2019–2026, none on this problem); web search "monotone paths product of simplices
number of paths by length log-concave Laguerre real-rooted Juhnke Poullot Problem 3.13" (only
the source, a Poullot poster, Lorentzian-polynomial papers). NO-EARLIER-MATCH.

## 6. Reproducibility

No computation used or bundled; none added (scratch check above recorded only). Added a
Reproducibility line.

## 7. Changes made

- bfab1e0 [Wave 55.1] Quote Problem 3.13, fix source dating, credit Black, Laguerre and Newton
- c107fea [Wave 55.1] Make classical citations generic (locations not re-checked)
- (follow-up commit, made while reviewing Wave 55.2) [Wave 55.1] Restore the IMRN journal reference
- (this commit) [Wave 55.1] Add review report

## 8. Open gaps and coordinator requests

None. `catalog.tsv` scope/credit column replacement: "Credits Black's two-factor count (thesis
2024) and classical Laguerre/Newton facts; answers Juhnke–Poullot Problem 3.13 (arXiv:2504.20739,
open through v3, Aug 2026): N_m/(D)_m log-concave and N_m strictly log-concave for every product
of simplices (coherent-path enumeration and OGF real-rootedness unclaimed)." Rank 90 looks
reasonable (complete answer to a posed problem, short argument). The same source's Problem 3.12
is the target of Wave 55.2.
