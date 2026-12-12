---
id: Wave 32.1
rank: 248
path: self-posed/wave-32-1-composition-ideal-enumerator-classification/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — maximum-split identity is Zhang–Zhang arXiv:2611.28619 Lemma 2.1; (2,1)^m unimodality is in Yonezu, Zenodo 23954556 (4 Nov 2026)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The refined signature classification, the binary ordinary-rank equality classification and the binary unimodal subclass are correctly proved; the factorization they rest on was already Zhang–Zhang's Lemma 2.1 (credited only for monotone arms in the file) and Yonezu's earlier note covers the (2,1)^m part of the application, so the credit was corrected.
---

## 1. Statement reviewed

For a composition w, F_w(z_1,…,z_m) is the letter-refined generating polynomial of the distinct
generalized subwords of w (u ≤ w if u embeds by increasing indices with u_j ≤ w_{i_j}).
(1) F_w = F_v iff w and v have the same recursive signature (maximum m, multiset of signatures of
the blocks between all copies of m, empty blocks included). (2) For hosts over {1,2}, the ordinary
rank polynomials F_w(x,x²) agree iff the run counts c_r agree for r ∉ {0,2} and c_0+2c_2 agree;
the number of classes at weight n equals the number of partitions of n+2 into parts in
{2,3,5,6,…}. (3) Application: every binary host with at most one run of ones of length ≥ 3 has a
unimodal rank polynomial.

Source: Vatter, arXiv:2602.16355v4 (v1 18 Feb 2026, v4 25 Nov 2026), Conjecture 2.6 (principal
downset of every composition is rank-unimodal in the subword order); read in the v4 HTML together
with Corollary 2.5 and the final "Updates" section (which only mentions Lizhong Chen's announced
partial results for this conjecture). The equality classifications are self-posed and correctly
labelled as such; (3) is partial progress on Conjecture 2.6 and is labelled so. No Lean badge.

The catalog and RANKING blurb say "binary exceptions for composition-ideal enumerator
unimodality"; "exceptions" suggests counterexamples, whereas the file proves unimodality for a
binary subclass. Replacement text in §8.

## 2. Correctness

Read in full (the file is short): first-failing-word identity B = 1 − (1 − Σz)F (each successful
word extended by one letter gives each nonempty successful word or first failing word once ✓);
the split B_m(umv) = B_m(u)B_m(v) by the shortest failing prefix ✓; the refined converse —
each block factor is linear in z_m with coefficient F_{u_i} and constant term d with
d + (1 − Σ_{a<m} z_a)F_{u_i} = 1, hence primitive and irreducible, and UFD recovers the multiset of
block enumerators; induction on the maximum ✓. The class-count recursion for H_m (multisets of at
least one block, weight charged m per block minus one) ✓.

Binary rank: (1−x)g_r = 1 + x^{r−1}(1−x−x²) ✓ (expanded); a common root ζ of g_r, g_s gives
ζ^{r−s} = 1 (since 1−ζ−ζ² = 0 would force 1 = 0) and |1−ζ−ζ²| = 1, and on |ζ| = 1 that modulus is
√(1+4(Im ζ)²), so ζ = −1 ✓; private roots of g_1 = 2+x and of g_r, r ≥ 3 (x-coefficient 1 ≠ r) ✓;
the remaining factor is (x(1+x))^{c_0+2c_2} ✓.

Application: read in full. The rank-difference identity f_j − f_{j−1} = g_{j−2} − b_{j−r−1} (j ≥ 1)
I re-derived from F = [r+1]·(1+x²G) + x^{r+1}G and b_i = [i=0] − g_i + g_{i−1} + g_{i−2}, including
the j = r+1 boundary ✓. The lemma "B weakly increasing through m+1" (propagation of strict
positivity of d_j via d_j = d_{j−1} + d_{j−2} − Δb_j) ✓. The three i-ranges cover all i and give a
plus-then-minus pattern ✓. Partial products: φ_0, φ_1, φ_2 log-concave with interval support,
φ_r (r ≥ 3) unimodal (1,…,1,2,1); placing the long run first (allowed because F depends only on
the run multiset, by (2)) makes every partial product unimodal by strong unimodality ✓.

Independent scratch checks (not bundled): refined classes by weight for hosts with max ≤ 1, 2, 3
up to weight 10 by brute force (1,1,2,2,4,4,7,8,12,14,21 for m = 2; 1,1,2,3,5,7,12,18,27,42,64
for m = 3) agree with the H_m recursion; 20000 random binary hosts with one run of length 3–39
plus runs in {0,1,2} gave unimodal F (via the product formula, itself cross-checked against
brute force on two hosts); 20000 random general binary hosts found no non-unimodal case.

## 3. Edge cases and hypotheses

Empty host and empty blocks handled (F = 1, empty signature). r = 0 step handled separately
(f_0 = f_1 = 1). m = 0 (first mode at 0) handled. The ordinary classification is only for parts
≤ 2; the file says the case of larger parts is undetermined.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Vatter, arXiv:2602.16355v4, Conj. 2.6, Cor. 2.5 | source question | opened (HTML), read §2 and Updates |
| Zhang–Zhang, arXiv:2611.28619v2, Lemma 2.1, Thm 1.1 | context; same split identity | opened (HTML), read §1–2 and searched the text |
| Chen, SSRN 7385218 | context only | not opened; content as reported by Zhang–Zhang |
| Yonezu, Zenodo 23954556 | context (added in review) | PDF opened, §1–3 read |
| Ibragimov / Keilson–Gerber strong unimodality | application | standard; the file also proves the needed direction |

## 5. Prior work

Queries. arXiv search (web interface; API was rate-limited): `"subword order" compositions`,
`"generalized subword"`, `layered permutations unimodal`, `rank-unimodality compositions`,
`distinct patterns layered permutation` — only 2611.28619, 2610.33037 (Chow polynomials, unrelated),
and the Sagan–Vatter / Bergeron et al. composition-poset papers. Web search for the conjecture and
for equality of rank polynomials of compositions — nothing beyond the above. Zenodo:
`"generalized subword"` (2 hits: Yonezu 23954556; an unrelated Chow-polynomial note),
`"composition ideal"`, `"composition ideals"` (Zhang–Zhang materials 24420830, created
2026-11-21T17:19:39Z), `"Conjecture 2.6" Vatter` (65 hits, none on compositions),
`"2602.16355"` (0), `"rank-unimodal" AND composition`, `"layered permutation" AND unimodal`,
`"subword enumerator"` (0). ZENODO-OVERLAPS.md has no row for Wave 32.1.

Findings.
- Zhang–Zhang (arXiv v1 2026-11-21, v2 2026-11-27; before 2 Dec 2026), Lemma 2.1 eq. (2.2):
  F_{XMY} = A + B + (S_M − 1)AB for arbitrary X, Y with M ≥ max — algebraically the ordinary-rank
  form of B(XMY) = B(X)B(Y). The file credited them only for "peak-factor identities for monotone
  arms"; corrected.
- Yonezu, Zenodo 23954556, created 2026-11-04T15:35:21Z (before 2 Dec 2026): unimodality for
  (a,b)^m, a > b ≥ 1. Its binary case (2,1)^m (runs 0,1,…,1) lies inside the entry's application
  class. Nothing on equality classification. Not credited in the file; added.
- No earlier match for the refined signature converse, the binary equality classification or
  the "at most one long run" binary class.

Classification NEW-EXTENSION: the factorization and part of the application are prior; the two
equality classifications and the unbounded binary subclass (beyond one-descent, bitonic and
(a,b)^m) are not in those works.

## 6. Reproducibility

Computation is SANITY-ONLY. Run from a clean worktree in the entry's directory:
- `python3 checks/composition_enumerator_classification.py` — exit 0, ~3 s (3280 ternary hosts,
  443 classes; 28656 binary hosts through weight 20).
- `python3 checks/composition_rank_screen.py` — exit 0, ~20 s (5461 cross-checks; 33149 binary
  hosts; 10000 seeded hosts, no valley).
Added a Reproducibility section with these commands to the proof file.

## 7. Changes made

- 146eb63 [Wave 32.1] Correct credit for the maximum-split identity and add prior-work section
- [Wave 32.1] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` and `RANKING.md` blurb: replace "Equality converses, signature test, and binary
  exceptions for composition-ideal enumerator unimodality (crediting Vatter v4 and Zhang–Zhang Nov
  2026)." with "Classifies when two composition ideals have equal refined subword enumerators
  (recursive signature test) and equal binary rank polynomials, and proves rank-unimodality for
  binary hosts with at most one run of ones of length at least three (split identity from
  Zhang–Zhang Nov 2026; (2,1)^m case in Yonezu, Zenodo, Nov 2026)."
- `catalog.tsv` credit column: "Credits Vatter v4 Conj. 2.6, Zhang–Zhang arXiv:2611.28619 (Lemma
  2.1 split identity; one-descent and bitonic unimodality) and Yonezu Zenodo 23954556 ((a,b)^m
  unimodality); retained scope is the two equality classifications and the binary
  one-long-run unimodal class."
- Rank 248 looks about right (self-posed, correct, modest partial progress).
