---
id: Wave 13.6
rank: 192
path: results/enumerative-combinatorics/wave-13-6-two-sided-permutation-orbit-asymptotics/PROOF.md
date: 2026-12-12
verdict: VERIFIED-AFTER-REPAIR
correctness_basis: targeted read
scope_change: none
prior_work: PARALLEL-WORK — same sharp fixed-k rate (Problem 3) in Z. He, Zenodo 24806653 v1.0 (created 2026-12-04 01:20 UTC); all-orders expansion only in its v1.1 (25063799, created 2026-12-10 23:14 UTC, later record)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 1
open_gaps: 0
confidence: high
depends_on: none
summary: For each fixed k ≥ 3, R(n,k) = Σ_{d=2}^{D} Σ_{μ⊢d, no 1s} z_μ^{k−2}/(n)_d^{k−2} + O(n^{−(D+1)(k−2)}), so R ~ 2^{k−2} n^{−2(k−2)}; correct after fixing an N² slip in one discarded-profile bound (k = 3 needed source Lemma 3.2); the sharp rate is Theorem 1 of He's Zenodo v1.0 of 4 Dec 2026.
---

## 1. Statement reviewed

N = n!, T(n,k) = number of orbits of k-subsets of S_n under x ↦ g x h⁻¹, Λ = binom(N,k)/N²,
R = T/Λ − 1, s = k − 2. Theorem: for every fixed k ≥ 3 and D ≥ 2, R(n,k) = Σ_{d=2}^{D} (Σ_{μ⊢d,
m₁(μ)=0} z_μ^s)/(n)_d^s + O_{k,D}(n^{−(D+1)s}); hence R ~ 2^s n^{−2s}; coefficients of n^{−j} are
nonnegative integers with a counting interpretation.

Source: Bouthat–Tripathi, arXiv:2508.07463v1 §5 (opened; §§4–5 read): Problem 3 "For a fixed value of
k, what is the optimal convergence rate of R(n,k) → 0?", after noting their bound C_k/n^{max{2,k−4}} and
that k = 3 makes n^{−2} sharp uniformly; Problem 4 asks for a 1/n expansion "for each fixed n" (the entry
reads this as fixed k, reasonably, and says so). The theorem answers Problem 3 for all fixed k ≥ 3
exactly, and Problem 4 in the fixed-k reading. Header scope line rewritten (it said only "fixed-k
correction at Q3"). The companion section on log-concavity (Problem 2) is not part of the ranked claim;
read for coherence only.

## 2. Correctness

Read in full: Burnside separation, the discarding of non-singleton profiles, the singleton profile
reduction, the support tail bound and the coefficient expansion.
- Burnside weights 1/(z₁z₂) and the normalisation k!N^{2−k}(1+O(1/N)) ✓. Deficit h ≥ 3: O(N^{2−h}) ✓.
  h = 2 (one 3-cycle or two 2-cycles plus singletons): keeping one factor F_p/N and source Lemma 3.2
  (|T_{ν₁,ν₂}(p)| ≤ p^{(1−n)/p} N √(z₁z₂) for prime p; opened) plus Cauchy–Schwarz gives
  p^{(1−n)/p} p(n) ✓.
- **Error found and repaired (h = 1: one 2-cycle and a = k − 2 singletons).** The text claims
  O_k(N^{−a−1} Σ z^{a−2}); the correct bound from F₁ = z and F₂ ≤ N is O_k(N^{1−a} Σ z^{a−2}). For a ≥ 2
  this is O(p(n)/N), fine. For a = 1 (k = 3) it is O(1), which does not suffice. Repaired in place: use
  Lemma 3.2 at p = 2 with equal types, F₂/N ≤ 2^{(1−n)/2} z, giving C p(n) 2^{(1−n)/2} (this is exactly
  Bouthat–Tripathi Prop. 4.2, k = 3, λ = (2,1)). The conclusion and everything downstream are
  unchanged. The supporting file's version of this step (O(N^{2−k+b}) Σ z^{a−2}, leftover cases sent
  to Prop. 4.2) was already correct.
- Singleton profile: (z)_k = z^k + O(z^{k−1}) and Σ_{ν≠id} z^{k−3} ≤ p(n)N^{k−3} give the
  O(p(n)/N) error ✓.
- Tail: z_ν/N = z_μ/(n)_d ✓; z_μ ≤ Π(j m_j)^{m_j} ≤ d^{d/2} (at most d/2 parts, each j m_j ≤ d) ✓;
  (n)_d ≥ (N^{1/n})^d ≥ (n/e)^d ✓; p(d) ≤ 2^d ✓; for d ≤ n the terms are ≤ (2e^s n^{−s/2})^d, geometric
  from L = 2(D+1) ✓; finitely many intermediate supports O(n^{−ds}) ✓; d = 2 is the transposition,
  z = 2 ✓.
- Coefficients: expanding (n)_d^{−s} = n^{−ds} Π_{a<d}(1 − a/n)^{−s} gives the multiset description ✓.
  Recomputed with sympy: k = 3 gives 2, 5, 23, 106, 537 for n^{−2..−6} (the Ben Geloun–Ramgoolam
  rank-3 numbers, also stated in He's v1.1), k = 4 gives 4, 8, 21, 70, … from n^{−4}.

## 3. Edge cases and hypotheses

k = 2 excluded (T(n,2) = p(n) − 1, ratio grows) ✓; k = 3 is the case that needed the repair; constants
depend on k and D only; Problem 4 "fixed n" reading is stated.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Bouthat–Tripathi, arXiv:2508.07463; J. Algebraic Combin. 63 (2026) art. 42 | Burnside formula (Cor. 2.3), Lemma 3.2, Prop. 4.2, Problems 3–4 | opened; §§2–5 read; journal data via Crossref |
| Ben Geloun–Ramgoolam, arXiv:2106.01470; J. Phys. A 55 (2022) 435203 | context (rank-3 expansion); supporting file uses Thm 3 for the tail | metadata (title fixed in the citation); not opened |
| He, Zenodo 24806653 (v1.0) and 25063799 (v1.1) (added) | — (same theorem) | both PDFs downloaded and read in full |
| trureturing Problem 2 page | companion only | URL resolves (HTTP 200); content not read |

## 5. Prior work

Zenodo API: `GET /api/records/25063799/versions`: two versions of concept 24806652 —
**24806653, v1.0, created 2026-12-04T01:20:29 UTC**, "Sharp asymptotics and shape obstructions for
permutation subset orbits" (4 pp.); 25063799, v1.1, created 2026-12-10T23:14:35 UTC, "Uniform expansions,
shape obstructions and centralizer powers…" (5 pp.). Searches: `description:Bouthat` (3: He 25063799; two
unrelated Bouthat records), `description:"k-subsets" AND description:permutations AND
description:orbits` (1: He), `description:Tripathi AND description:orbits` (1: He), `"2508.07463"` (0).
arXiv: id lookup (no newer version of the source), `abs:"two-sided" AND abs:permutations AND
abs:orbits` (2, unrelated), `abs:Bouthat OR abs:"k-subsets of permutations"` (3, unrelated); Semantic
Scholar citations of 2508.07463: none. No OEIS sequence applies (the k = 3 coefficients are BGR's).

Theorem-by-theorem comparison:
- v1.0 Theorem 1: for each fixed k ≥ 3, R = (N/z_*)² binom(z_*,k)/binom(N,k) + O_k(n^{−3(k−2)}) +
  O_k(e^{−cn}) ~ 2^{k−2} n^{−2(k−2)}, z_* = 2(n−2)!; same proof structure (deficit decomposition,
  Lemma 3.2 prime bounds, support bound z_ρ ≤ s^{s/2}). This is the entry's D = 2 case, i.e. the
  complete answer to Problem 3. **v1.0 is the first version containing the result**, created inside the
  window 2 Dec – 10 Dec 07:26 UTC → PARALLEL-WORK.
- v1.1 adds Theorem 2: all-orders expansion with coefficients A_j(h) = [x^j] Σ_s Σ_{ρ⊢s, m₁=0} z_ρ^t x^{st}
  Π(1 − ℓx)^{−t}, uniform over 3 ≤ k ≤ N − 3 — the entry's expansion (and more: uniformity in k). Created
  after the public release: later record, classification unchanged.
- Only in the entry (relative to v1.0): the expansion for D ≥ 3 and its coefficient interpretation;
  the companion strict log-concavity on 4 ≤ k ≤ N − 4 (not in either version). Only in He: Problem 5
  centralizer-power theorem; explicit n ≥ 6 log-concavity failure; (v1.1) uniformity in k.
No pre-2-December work containing the sharp fixed-k rate was found; BGR's expansion concerns the
centralizer sum, not the orbit count, and Bouthat–Tripathi state only the k = 3 sharpness.

## 6. Reproducibility

No computation in the proof; none bundled. The sympy coefficient recomputation above was done in a
scratch directory and is recorded in a short Reproducibility section of the proof file.

## 7. Changes made

- d0bc692 [Wave 13.6] Correct the one-transposition profile bound and credit He's Zenodo note

## 8. Open gaps and coordinator requests

No open gap. Requests:
- Add the "Independent overlapping work" notice for Z. He, Zenodo 10.5281/zenodo.24806653 (v1.0, created 2026-12-04 01:20 UTC) with `review/tools/overlap_notices.py`; update `review/ZENODO-OVERLAPS.md` row 116 (record 25063799 is v1.1; the overlapping first version is 24806653).
- `catalog.tsv` credit column: "Problem 3 sharp rate also in Z. He, Zenodo 10.5281/zenodo.24806653 (v1.0, created 4 Dec 2026, 01:20 UTC), Theorem 1; all-orders expansion in its v1.1 10.5281/zenodo.25063799 (10 Dec 2026, 23:14 UTC, after release). Uniform O(n^-2) and k=3 sharpness: Bouthat–Tripathi; centralizer-sum expansion: Ben Geloun–Ramgoolam (2022). Internal duplicate 18.1 merged."
- `catalog.tsv` scope / `RANKING.md` blurb: "Bouthat–Tripathi Problem 3: for fixed k≥3 the relative error is 2^(k−2)n^(−2(k−2)) (same rate in He's Zenodo note of 4 Dec 2026), with an all-orders fixed-k expansion in centralizer powers."
- Rank 192: the headline is shared with He's v1.0; the remaining extra (fixed-k expansion) is also in He's later v1.1; consider moving slightly down.
