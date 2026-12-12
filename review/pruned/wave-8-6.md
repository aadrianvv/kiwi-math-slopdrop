---
id: Wave 8.6
rank: 183
path: partials/wave-8-6-grid-no-five-coplanar/PROOF.md
date: 2026-12-12
verdict: SCOPE-CHANGED
correctness_basis: targeted read
scope_change: the "sharp order N² in dimension four" claim is withdrawn (no such construction in the entry; the file proves B_4(N) ≥ cN); what remains is the explicit bound B_d(N) ≥ c_d N^(4k+max(0,⌊(r−1)/2⌋)), d = 9k+r
prior_work: KNOWN-RESULT — bound implied in every d ≥ 3 by Ghosal–Goenka–Keevash, arXiv:2509.06935 (8 Sep 2025; DCG 2026) Thm 1.1; same norm-graph method with a larger exponent in Y. Yu, Zenodo 24803268 (created 2026-12-03 23:26 UTC)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The explicit nine-dimensional norm-graph product construction is correct, but its exponent is below the published d/2 (d ≥ 5) and N²/(log N)^{1/4} (d = 4) bounds of Ghosal–Goenka–Keevash, and the dimension-four Θ(N²) claim in the catalog is not supported by anything in the entry.
---

## 1. Statement reviewed

B_d(N) = max size of S ⊆ [N]^d meeting every real affine 2-plane in at most four points. PROOF.md
theorem: for every fixed d ≥ 3, writing d = 9k + r (0 ≤ r ≤ 8), B_d(N) ≥ c_d N^{4k + max(0,⌊(r−1)/2⌋)};
the set built also has no three collinear points. Exponents: d = 3,4 → 1; 5,6 → 2; 7,8 → 3; 9 → 4.

Source: Green, *100 open problems*, Problem 74 (opened, p. 36): "What is the largest subset of [N]^d
with no 5 points on a 2-plane?"; Green does not know whether N^{d−100} is possible. The entry is a
lower bound only, as the file says.

**Scope mismatch.** `catalog.tsv`/`RANKING.md`/READMEs say "Established sharp order N² in dimension
four and a lifting reduction". Nothing in the entry proves Θ(N²) in d = 4: PROOF.md gives N^1 there,
and the supporting notes only refer to "the saved quartic construction" / "the dimension-four
trace-pencil construction" (a five-variable two-quadric pencil) without giving it. The "lifting
reduction" in the supporting note is a structural remark (a real coplanar quintuple in an injective
lift must contain four points of one modular line fiber), not a bound. Scope note added to PROOF.md
and to the supporting note; catalog text requested in §8.

## 2. Correctness

Targeted read of the whole PROOF.md (it is short), all steps checked:
- Blocks X_m = {(x, x², f(x))} ⊂ F_p^{2m+1}, |X_m| = p^m; f anisotropic of degree 3 (m = 1, 2) or
  the norm (degree 3, 4 for m = 3, 4) ✓ (an irreducible binary cubic has no projective root ✓).
- Lines: rank 0 → ≤ 1; rank 1 → the x²-coordinate gives a nonzero quadratic in t (leading u² ≠ 0) → ≤ 2 ✓.
- Planes, rank 1: fibre direction W is one-dimensional; the coefficient vectors (0, f(u)) (top degree)
  and (u², ·) (degree 2) are independent, so not both in W; a functional killing W gives a nonzero
  polynomial of degree ≤ 4 in t ✓. Rank 2: two embeddings σ₁, σ₂ of K with σ₁(v/u) ≠ σ₂(v/u) exist
  because v/u ∉ F_p; leading forms (sσ_i u + tσ_i v)² are squares of non-proportional linear forms, so
  the two affine quadrics share no component; Bézout ≤ 4 ✓.
- Products: line → some factor projection injective ✓; plane → either a factor projection is
  injective, or two rank-one projections with distinct kernels exist (the kernels intersect in 0
  because the total map is injective) and their product is injective with image in a 2×2 grid ✓.
- Lift: prime N/2 < p ≤ N; vanishing 3×3 minors over Z reduce mod p ✓. Exponent bookkeeping recomputed
  for d ≤ 400 ✓.
The supporting two-quadric barrier (not part of the ranked claim) was read for coherence: the
nonsplit-pencil step uses χ(f(t)) constant and Weil |Σχ(f)| ≤ 5√q, contradiction iff q > 25 ✓ (matches
the hypothesis); the rest not checked in detail.

## 3. Edge cases and hypotheses

d = 3 is the modular moment curve (classical). r = 0, 1, 2 drop the residual block (legitimate for a
lower bound). No constraint on p beyond being prime is needed.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Green, 100 open problems, Problems 73–74 | source question; Dvir–Lovett context | opened (PDF, pp. 35–36) |
| Ghosal–Goenka–Keevash, arXiv:2509.06935; DCG 76 (2026) 1886–1911 (cited in supporting note) | baseline bound; Prop. 1.8 counts | opened, §1 read; Thm 1.1 and Prop. 1.8 match the supporting note's use; journal data via Crossref |
| Weil character-sum bound (supporting) | barrier theorem | standard; not re-checked |
| Y. Yu, Zenodo 24803268 and 24805449 (added) | — (parallel work) | PDFs downloaded; abstracts, theorems and first two pages of proofs read |

## 5. Prior work

Queries: arXiv API `au:Keevash AND au:Goenka` (→ 2509.06935, 2607.05255), `abs:coplanar AND abs:grid`,
`abs:"no five" AND abs:plane`, `abs:"Green" AND abs:"coplanar"` (→ 2610.14032, Problem 73, different
problem), `abs:"affine degeneracies"`, `abs:"subspace evasive" AND abs:grid` (Sudakov–Tomon 2022),
`abs:"no four coplanar"`; web search for Green 74 / no-five-coplanar; Semantic Scholar citations of
2509.06935 (none returned). Zenodo API: `description:"coplanar" AND description:grid` (23 hits),
`"no five" AND coplanar` (6 hits), `"Green" AND "Problem 74"`, `description:"2-plane" AND
description:Green`, `description:"lattice cube" AND description:plane`. Zenodo hits on this problem,
all by Y. Yu: 24803257, 24803264 (N = 3, d → ∞; different regime), 24803268 (norm graph, 7k+r),
24803270 (Poisson law d ≥ 5), 24805449 (exponent ⌊2(d−1)/3⌋), 24808588 (d = 4 count and Poisson law).

- **KNOWN-RESULT.** GGK Theorem 1.1 (k = 2, r = 5) gives Ω(N^{d/2}) for d ≥ 5, Ω(N²/(log N)^{1/4}) for
  d = 4 and Ω(N) for d = 3 (arXiv v1 8 Sep 2025; DCG published 16 Jul 2026). Since
  4k + ⌊(r−1)/2⌋ ≤ d/2, the entry's bound follows in every d ≥ 3. Lefmann's and Sudakov–Tomon's older
  bounds are weaker for these parameters (as GGK explain). The only thing of the entry not in GGK is
  that the construction is explicit/deterministic.
- **Parallel work (same method).** Yu, Zenodo 24803268 (created 2026-12-03 23:26 UTC), Theorem 1:
  graph G = {(x, Q(x), R(x)) : x ∈ F_{p^4}} with Q the quadratic norm to F_{p²} and R the quartic norm,
  the same rank-0/1/2 plane analysis, products and mod-p lift; a 7-dimensional block with p⁴ points,
  exponent 4⌊d/7⌋ + a_r ≥ the entry's exponent for all d ≥ 3 (checked d ≤ 400). It contains the entry's
  inequality. Yu, Zenodo 24805449 (created 2026-12-04 00:45 UTC): exponent ⌊2(d−1)/3⌋, including an
  explicit Ω(N²) for d = 4 — i.e. the dimension-four claim the catalog makes for this entry.
  Since a pre-2-December work already contains the result, the class is KNOWN-RESULT; the Yu notes are
  recorded for completeness (the coordinator may decide whether a notice is wanted).
- Two-quadric barrier (supporting): no earlier occurrence found; not ranked.

## 6. Reproducibility

No computation in the proof; none bundled. Exponent comparison (entry vs GGK vs Yu) recomputed in a
scratch Python one-liner.

## 7. Changes made

- 2f5aee5 [Wave 8.6] Credit Ghosal-Goenka-Keevash bound and withdraw dimension-four claim
- (this report) [Wave 8.6] Add review report

## 8. Open gaps and coordinator requests

No open gap in the stated theorem. The d = 4 construction referred to in the supporting notes is
missing from the entry (add to `ARCHIVE-REQUESTS.md` if the original material should be recovered; it
would in any case overlap Yu's Zenodo 24805449 of 4 Dec 2026).

- `catalog.tsv` scope: "For fixed d, how large can a subset of [N]^d be if no affine 2-plane contains five distinct points? — An explicit finite-field norm-graph product construction giving N^(4k+max(0,floor((r−1)/2))) for d=9k+r, with no three collinear; the bound is weaker than the published Ghosal–Goenka–Keevash bounds (N^(d/2) for d≥5). No dimension-four N² construction is included."
- `catalog.tsv` credit: "Bound already implied by Ghosal–Goenka–Keevash, arXiv:2509.06935 (DCG 2026), Thm 1.1 (k=2, r=5). Same norm-graph method with a 7-dimensional block (larger exponent) in Y. Yu, Zenodo 10.5281/zenodo.24803268 (3 Dec 2026); explicit Ω(N²) in d=4 in Yu, Zenodo 10.5281/zenodo.24805449 (4 Dec 2026)."
- `RANKING.md` blurb: same as the scope text.
- Title could be kept; rank 183 looks too high: the entry's bound is dominated by a 2025 publication and by parallel work with the same method; suggest moving to the bottom of the partials.
