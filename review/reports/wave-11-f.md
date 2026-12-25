---
id: Wave 11.F
rank: 1930
path: results/graphs-and-algorithms/wave-11-f-feigenbaum-spectral-limit/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — Flanagan–Lacasa–Nicosia (J. Phys. A 2020, arXiv:1903.00754) §3.1 shape remark and §3.2 conjectured bound (3.1); F_n = Farey graph F(n) (Zhang–Comellas 2011), no spectral results found under either name
replay: formalization/replays/check-wave11-f-cold.sh — strict 24-module cold replay, 40 allowed-axiom reports
computation_role: THEOREM-CRITICAL for the original written proof; SANITY-ONLY for the Lean closure
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (multiplicity bound superseded by Audit 2.5)
summary: The interlacing argument gives uniform O(2^-n) convergence of the eigenvalue CDF of F_n to a continuous CDF, and the Schur-recursion analysis gives ρ_n = 2√n + 2 + O(n^-1/2) and the source's conjectured bound (3.1) for n ≥ 1 (exact n = 2..13 replay); edits add definitions, the Farey-graph identification, credit and replay notes.
---

## 1. Statement reviewed

F_n on {0,…,2^n}, edges {q2^j,(q+1)2^j}; N_n = 2^n+1. (a) PROOF.md: the CDF H_n of the uniform
measure on the N_n eigenvalues of A(F_n) converges uniformly, at rate O(2^-n), to a continuous
CDF; every eigenvalue has multiplicity ≤ 2. (b) supporting/FEIGENBAUM-PERRON.md (the ranked
blurb's claim): ρ_n/√n → 2, ρ_n = 2√n + 2 + O(n^-1/2), and ρ_n ≤ (4/3·n(n+1)(n+2))^{1/3} for
n ≥ 1. Source arXiv:1903.00754 (PDF read, §§2.1, 3.1, 3.2, 3.5): §3.1 says "the spectrum appears
to be converging to a particular shape as n increases" (no precise conjecture — (a) is one
formalization); §3.2: "our aim is to explain this scaling [λmax ∼ n^{1/2}] by finding adequate
bounds" and conjecture (3.1). (b) answers both; (3.1) is false at n = 0 (ρ_0 = 1 > 0), which the
entry correctly excludes, and holds with equality at n = 1. Scope line accurate. Mismatch in
shared files: the title names (a) but the RANKING/catalog blurb describes only (b) (§8).

## 2. Correctness

Read in full (no Lean):
- (a) Rank argument: deleting 0, 2^{n−1}, 2^n from F_n leaves two copies of F_{n−1} minus its
  terminals (no level-≥n−1 edges survive; checked against the edge list). Interlacing gives
  count differences in [0,3] and [0,4], sizes N_n and N_n+1, so ‖H_n − H_{n−1}‖ ≤ 4/N_n + 1/N_n.
  Limit is a CDF (limits at ±∞ by comparison with a fixed H_m). Multiplicity ≤ 2: nonzero-pivot
  case leaves a 2×2 block; zero-pivot case — d_j ≠ 0 via y_j + 2d_j = y_{j−1} + 2 and the √2
  embedding (y_{j−2} = −4+2√2 < 0 ⇒ d_{j−1} ≤ 1), then kernel ⊂ ker Bᵀ × (unique lift) of
  dimension ≤ 1. Same argument as Audit 2.5 (reviewed there). Continuity from jumps ≤ 2/N_n.
- (b) Schur recursion re-derived (eliminating the glued terminal: diagonal a_j − d_j²/y_j,
  off-diagonal −1 − d_j²/y_j). PD criterion: all y_j > 0 and a_n > d_n (d_n > 0 when pivots are
  positive). Upper/lower limit arguments: invariant 1 ≤ d ≤ θ = 1+4/K while y ≥ K (needs θ ≤ 2),
  squared decrement 4d² − 4d⁴/y² ∈ [4 − 4θ⁴/K², 4θ²], ≥ 2d² when the next pivot is positive;
  first-exit and step-count arguments checked. Second-order: d_j = 1 + 1/y + 2/y² + O(y^-3)
  re-expanded; Ψ(y) = y² − 4y decrement = 4 + O(y^-3) (coefficients 8−8 and 20−16−4 cancel);
  error sum bounded by Σ(K²+2i)^{-3/2}; n − T = O(1); gives x² − 4x = 4n + O(1). Bound (3.1):
  orientation B (out-degree ≤ 2, in-degree ≤ max degree 2n) gives ρ ≤ 2√(‖B‖₁‖B‖_∞) = 4√n,
  ≤ RHS iff n³ ≥ 48², i.e. n ≥ 14; n+1 ≤ RHS iff (n+3)(n−1) ≥ 0. All correct.
- Numerical sanity (not bundled, float): ρ_n from bisection on the recursion agrees with dense
  eigvalsh for n ≤ 8; (ρ_n − 2√n − 2)√n = −3.10, −3.31, −3.43, −3.48, −3.50, −3.50 for
  n = 10, 10², …, 10⁶; N_n‖H_n − H_{n−1}‖_∞ = 2.0 for n = 3…11 (≤ 5 claimed).

## 3. Edge cases and hypotheses

n = 0 (edge): (3.1) fails, excluded; n = 1 triangle: equality in (3.1), eigenvalue −1 double
(multiplicity bound 2 is attained, consistent with Audit 2.5's exception). "Sufficiently large n"
in (b) is ineffective but only asymptotic claims depend on it; (3.1) uses explicit thresholds.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Flanagan–Lacasa–Nicosia, arXiv:1903.00754 (J. Phys. A 53 (2020), DOI 10.1088/1751-8121/ab587f) | source; Prop. 2 (max degree 2n); (3.1) | opened, §§2.1, 3.1–3.3, 3.5 read; DOI via arXiv/Crossref |
| Zhang–Comellas, TCS 412 (2011) 865–875, arXiv:1105.0575 | F_n ≅ Farey graph F(n) (added) | opened, Def. 2.1 and remark read |
| Zhang–Wu–Comellas, Physica A 391 (2012) 3342–3349, arXiv:1201.4228 | spanning-tree count (added, credit only) | opened; eq. (38) checked against source Table 1 (3, 21, 945, 1845585) |
| Flanagan thesis (tree-number conjecture "proved") | supporting-file remark | could not access; left as stated, hedged |
| Cauchy interlacing, Perron–Frobenius | standard | — |

## 5. Prior work

Queries: arXiv `abs:"Feigenbaum graph"` (3 hits), `ti:"Farey graph(s)"` (13 hits: model theory,
ubiquity, spanning trees, Tutte polynomial — no spectra), `abs:Farey AND abs:Laplacian`,
`abs:Farey AND abs:spectra`, `abs:"maximal outerplanar" AND abs:"spectral radius"` (2609.33333,
minimum spectral radius of maximal outerplanar graphs — not this family); OpenAlex "Farey graph
spectrum", "Farey graph eigenvalue" (incl. Wang–Bao–Zhang, TCS 2019 "Combinatorial properties of
Farey graphs" — no abstract; title-level only); web search "Farey graph adjacency spectrum
largest eigenvalue". Semantic Scholar rate-limited (429). Key finding: F_n is the Zhang–Comellas
Farey graph, so the tree-number conjecture of the source was already solved in 2012; no
adjacency-spectral result found under either name. `NO-EARLIER-MATCH` for both (a) and (b); the
convergence method is standard interlacing.

## 6. Reproducibility

`python3 checks/verify_feigenbaum_bound_2_13.py` (from the entry folder): exit 0, 0.03 s, output
"All 12 exact rational Feigenbaum Perron bound checks (n = 2..13) passed." (matches baseline).
Code read: exact Fractions, all n = 2..13, checks positivity of all n pivots and a_n > d_n at
x = n+1 — exactly the PD criterion used. THEOREM-CRITICAL for (3.1) at n = 2..13 (the light-pass
entry in `computation-roles.tsv`, "proof text does not use the bundled computation", is wrong
for the supporting proof). Added a Reproducibility section.

## 7. Changes made

- f9752d2 [Wave 11.F] Add statement, prior-work credit and replay notes
- (this commit) [Wave 11.F] Add review report — campaign header line

## 8. Open gaps and coordinator requests

No gaps. Requests:
- `RANKING.md` / `catalog.tsv` blurb (title is about (a), blurb only about (b)). Replacement
  blurb: "Proves uniform O(2^-n) convergence of the eigenvalue CDF of the Feigenbaum (= Farey)
  graphs F_n to a continuous limit (§3.1 remark), and ρ_n = 2√n+2+O(n^-1/2) with the conjectured
  bound (3.1) for all n ≥ 1 (§3.2). Simple spectrum is Audit 2.5." Source column: "§§3.1–3.2".
- `catalog.tsv` credit column: append "F_n is the Zhang–Comellas Farey graph F(n) (TCS 2011);
  its spanning-tree count (Zhang–Wu–Comellas 2012) predates the source's tree-number conjecture."
- `review/computation-roles.tsv` Wave 11.F: 🖥️ / THEOREM-CRITICAL (n = 2..13 of (3.1)), from
  this report.
- Affects Audit 2.5: its prior-work search did not use the Farey-graph name; I found no simple-
  spectrum result for Farey graphs either, so its verdict stands.
- The original review's rank 65 was stale; current `integration/ranking.tsv` assigns rank 1930.

## Ranked-closure campaign audit (2026-12-25)

Added `wave11_f_ranked_closure`, packaging the actual empirical-CDF limit with continuous monotone limit and tails, multiplicity at most two, the all-`n≥1` cube-root bound, the explicit `26004/√n` deviation for `n≥34`, and the ratio limit two. This covers every obligation in the ranked row; the stronger simple-spectrum theorem remains separately credited to Audit 2.5.

The first cold attempt stopped on a missing mathlib olean. Subsequent attempts exposed only wrapper issues: a legacy-module import mismatch and a missing `open KiwiLean.Feigenbaum`. After warm-checking the corrected legacy wrapper, the final strict 24-module cold replay exited zero with 40 reports using only `propext`, `Classical.choice`, and `Quot.sound`.

The original Python finite pivot check was theorem-critical for the written supporting proof. It is not a premise of the Lean closure: `upper_small_rat` is checked locally with `decide +kernel`, and the remaining pivot estimates are Lean theorems. See `formalization/WAVE11-F-SCOPE.md`.
