---
id: Wave 16.6
rank: 78
path: partials/wave-16-6-monotone-hurwitz-uniform-genus/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — fixed-degree large-genus leading term covered by Accadia–Lewański–Ruzza arXiv:2604.12880 framework (eventual real zeros noted by Evidence Press, Nov 2026); uniform-in-d threshold not found
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The uniform threshold r ≥ 100 d log(10d) for real-rootedness and interlacing of deformed monotone Hurwitz polynomials is correctly proved by a contour shift; the header linked the wrong paper (ALR instead of Coulter–Do–Moskovsky) and statement/credit/replay sections were added.
---

## 1. Statement reviewed

For d ≥ 2, μ ⊢ d, g ≥ 0, r = d + ℓ(μ) − 2 + 2g ≥ 100 d log(10d): the connected deformed monotone
Hurwitz number H̃^t_{g,n}(μ) of Coulter–Do–Moskovsky (Def. 3.1, arXiv:2308.04015) has degree d−1,
a simple root 0 and d−2 simple negative roots, localized near t = 1 − D/j (D = d−1); if also μ+e_i
satisfies the threshold at r+1, the two polynomials interlace (strictly except at the common
root 0). Source: CDM Conjectures 3.13 (real-rootedness, all g, n, μ) and 3.14 (interlacing,
same g) — the entry proves both in the stated range only, and says so ("does not resolve small
genus"); it is correctly filed as a partial result. CDM's interlacing definition is non-strict,
so the common root 0 is allowed. The header's Target link pointed to arXiv:2604.12880
(Accadia–Lewański–Ruzza) labelled "Coulter–Do–Moskovsky (2025), Conjs. 3"; fixed to
arXiv:2308.04015 (Canad. J. Math. 2025), source year 2025.

## 2. Correctness

Read in full: the content-product formula (central element, coefficient at σ via central
idempotents; total absolute weight ≤ 1); the cumulant over set partitions of cycles (unique
interleaving by largest letter; hive weight and length additive; counts class functions); the
leading residue — recomputed: the residue of ∏_{c=0}^{D}(1+(t−1)cz)/(1−cz) at z = 1/D is
t·∏_{c=1}^{D−1}(Du−c)/(u^{D−1}(D−1)!) = A_D(t), the column pole gives sgn(μ)(−1)^r = +1 since
r ≡ d−ℓ (mod 2), so the term is 2D^r A_D/d!; zeros of A_D at u = i/D match CDM Conj. 3.15.
Sample-point lower bound (8d³)^{−d} (loose, checked). Contour shift to |z| = 1/h, h = ⌊D/2⌋+½:
crossed poles are ±1/C with h < C ≤ D; simplicity (content C > D/2 occurs at most once per shape
and in at most one cumulant block); residue = A_C times ≤ Δ further content factors each
≤ (1+4D)C ≤ 8d²; ratio |A_C/A_D| ≤ (10d)^{8Δ} re-derived (harmonic sum ≤ 4 log(2d), the i = j
factor ≤ 1+4dΔ, missing factors ≥ 1/(4d), factorial ratio ≤ d^Δ); multiplicity/character
counting per Δ (a rough tally of the stated factors stays below (10d)^{24Δ});
(C/D)^r ≤ e^{−rΔ/D}; the series < 1/4 since r/D ≥ 100 log(10d). Circle bound: denominators
≥ 1/(2D) (h half-integer), numerators ≤ 1+2D·D/h ≤ 7D; error ≤ h^r(14d⁴)^d; relative
(112d⁷)^d(h/D)^r with h/D ≤ 3/4 for D ≥ 2, < 1/4 at the threshold (checked:
r·log(4/3) ≥ 28.7 d log(10d) > d log(112d⁷) + log 4). Root count (D−1 sign changes, root 0, degree
≤ D) and grid alternation (cross-grid spacing ≥ 1/(D(D+1)) > sum of half-widths). No issue found.

## 3. Edge cases and hypotheses

d = 2: single transposition, polynomial ∝ t (immediate). d = 3: D = 2, h = 3/2, no crossed
near-poles; one negative root near t = −1 (CDM tables). The bounds use |t−1| = 1/u ≤ 2D, valid at
the sample points only, which is all the argument needs. The interlacing clause needs the
threshold for both profiles (stated).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Coulter–Do–Moskovsky, arXiv:2308.04015 (CJM 2025) | definitions, Conjs. 3.13–3.15, Prop. 3.9 | opened, §3 read |
| Accadia–Lewański–Ruzza, arXiv:2604.12880 | credited for leading term | opened; framework (1.21) covers G(z) = (1+(t−1)z)/(1−z); no mention of deformed monotone numbers or roots — credit reworded accordingly |
| Evidence Press release (26 Nov 2026) | credited for finer fixed-degree results | page fetched; anonymous, AI-assisted, unrefereed; joint regime listed open; r ≥ 200d² log(20d) for monotone approach — as cited |
| Coulter–Do, arXiv:2506.04002 | added (follow-up, conjectures still open) | opened, §4.3 |

## 5. Prior work

Queries: arXiv API `all:"deformed monotone Hurwitz"`, `abs:"monotone Hurwitz" AND abs:real-rooted`;
Semantic Scholar citations of arXiv:2308.04015 (one: Coulter–Do 2506.04002); web searches
"deformed monotone Hurwitz numbers real-rootedness interlacing" and "Coulter Do Moskovsky
conjecture real-rooted … large genus proof 2026". No proof of either conjecture in any range
found; the closest are the ALR leading term (fixed d) and the Evidence Press fixed-degree
analysis. Classification NEW-EXTENSION: the uniform-in-d threshold is what is added.

## 6. Reproducibility

Proof is analytic; scripts are SANITY-ONLY. `replay_hurwitz_uniform_bounds.py`: exit 0, 7.2 s,
"702 exact leading-term samples, 20884 near-pole ratios and 7021 disjoint alternating bracket
tests" / "258 direct transitive factorization coefficient tests" (exact arithmetic; the
sample checks are spot checks — 3 brackets per d — of constants the proof bounds analytically).
`scan_monotone_hurwitz.py`: exit 0, 1.8 s, last line "12 4911" (interlacing tested through a
single positive mix, a proxy). Both match the baseline. Added a Reproducibility section.

## 7. Changes made

- fb4e596 [Wave 16.6] Fix source link, add statement, prior work and replay sections
- (this commit) [Wave 16.6] Add review report

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` row Wave 16.6: year `2025`; source `Coulter–Do–Moskovsky, Conjs. 3.13–3.14 (arXiv:2308.04015; Canad. J. Math. 2025)`; source_url `https://arxiv.org/abs/2308.04015`; credit column: "Conjectures of Coulter–Do–Moskovsky; fixed-degree leading large-genus term from the Accadia–Lewański–Ruzza framework (arXiv:2604.12880), fixed-degree root motion in the Evidence Press release (Nov 2026); new: threshold r ≥ 100 d log(10d) uniform in d." Rank 78 looks reasonable.
