---
id: Wave 10.4
rank: 80
path: results/algebra-and-coding/wave-10-4-dense-permanent-one-edit-counterexample/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — Thomassé, Barbados 2016 open problems (no update recorded); tools classical (determinant lemma, rook expansion)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The Lean statements are exactly the negative answer to Thomassé's question (invertible mod 3, min degree 3m−3, permanent and every single-entry edit ≡ 0 mod 3, for arbitrarily large orders and any ε<1/2); only prior-work and reproducibility sections were added.
---

## 1. Statement reviewed

For every m ≥ 6 with 3 | m, M = J_{3m} − diag(B₀,…,B₀), B₀ = [[0,1,1],[1,0,1],[1,1,1]], is a 0/1
matrix with every row/column degree ≥ 3m−3, det M ≢ 0 (mod 3), per M ≡ 0, and per of M with any one
entry replaced by any residue ≡ 0 (mod 3); hence for each 0 < ε < 1/2 there are arbitrarily large
counterexamples with δ > (1/2+ε)n. Source (fetched,
web.math.princeton.edu/~pds/barbados2016/openproblems.html, 25th top-level item): "Let G=(A,B) be
bipartite, |A|=|B|=n, with minimum degree δ(G) > (1/2+ε)n and incidence matrix M so that det(M) ≠ 0
mod 3. Can we modify one entry of M so that its permanent … is not a multiple of 3? (Stéphan
Thomassé)". The entry answers it (negatively) in full; the header scope line is accurate.

**Lean.** SCOPES.md row → `KiwiLean/Wave10_4.lean`. `witness m` (1 off the diagonal blocks; in a
block, 1 only at the first two diagonal positions) equals J − diag(B₀). `dense_counterexample`
(3 | m, 6 ≤ m): card 3m, binary entries, row and column degree ≥ 3m−3, det ≠ 0 in ZMod 3, permanent
= 0, and `∀ r c a, (edit (witness m) r c a).permanent = 0` (any residue a, so both binary flips).
`arbitrarily_dense_counterexamples`: for 0 < ε < 1/2 and any N, some m with 3m > N and all degrees
> (1/2+ε)·3m (strict, as in Q25). This is the ranked claim. The closing t-edit extension is not in
Lean (the badge text does not claim it). No mismatch.

## 2. Correctness

`Lean` basis: read for coherence only. Quick recomputations: 1ᵀB₀⁻¹1 = 1 (B₀x = 1 gives x = e₃), so
1 − m·1 ≡ 1 (mod 3) exactly when 3 | m; per B₀ = 6 − 2 − 2 + 1 = 3; row zero counts 2,2,3. The t-edit
extension (not in Lean) read in full: expansion over partial matchings of changed entries times
complementary minors, each minor J − (B with j rows/cols removed) with ≥ m−2j ≥ 3 untouched blocks —
OK.

## 3. Edge cases and hypotheses

m ≥ 6 is needed for ≥ 3 untouched blocks after deleting one row and one column (m ≥ 5) together
with 3 | m. Edits to arbitrary residues covered. Small n are irrelevant to an ε-dense question with
arbitrarily large orders.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Barbados 2016 open problems, Thomassé | the question | opened; wording quoted above; no update listed |
| matrix determinant lemma; rook expansion per(J−H) (Riordan 1958) | det and per computations | standard; formula rechecked on B₀ |

## 5. Prior work

Queries: web search "Thomassé bipartite minimum degree determinant nonzero mod 3 modify one entry
permanent not multiple of 3"; arXiv API `abs:permanent AND abs:"modulo 3" AND abs:bipartite`,
`abs:"perfect matchings" AND abs:"modulo 3"`, `abs:permanent AND abs:determinant AND abs:"mod 3"`,
`abs:permanent AND abs:bipartite AND abs:mod`, `abs:permanent AND abs:"minimum degree"`,
`all:Barbados AND all:permanent` — no relevant hits. `NO-EARLIER-MATCH`.

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave10_4Closure.lean` packages the exact degree, determinant, permanent, arbitrary-residue edit, and arbitrary-density statements. `formalization/replays/check-wave10-4.sh` rebuilds both modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 4 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE10-4-SCOPE.md`.

`python3 checks/replay_dense_permanent.py`: exit 0, 0.1 s, output
`n=18: full rank, zero permanent, all cofactors zero via 18 block-orbit representatives`. Code
read: subset-DP permanent mod 3, Gaussian elimination mod 3; the 18 representatives are justified by
simultaneous block permutation (documented). SANITY-ONLY (Lean and the hand proof cover all m).
Added prior-work and reproducibility sections.

## 7. Changes made

- 6a0657e [Wave 10.4] Add prior-work and reproducibility sections
- (this commit) [Wave 10.4] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. Rank 80: the construction is a short block-diagonal example; rank looks reasonable.
