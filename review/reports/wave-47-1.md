---
id: Wave 47.1
rank: 255
path: results/discrete-geometry-and-tilings/wave-47-1-common-points-of-pencils/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — M=9n case: Lean proofs in public PRs opened 2026-12-01 (lefttosolve2/open-math-agents #174012 20:51 UTC, #173222 19:40 UTC); general-position case is an ST corollary
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: For M ≥ 3 pencils of at most n lines with centers not all collinear, the common set has O(n + n²/M) points, and 9n such pencils can have 2n−1 common points; the proof is correct, but the M = 9n case was already proved in public Lean pull requests opened on 1 Dec 2026 (not 5 Dec as stated), so only the variable-M bound and the construction are retained.
---

## 1. Statement reviewed

M ≥ 3 distinct centers, not all collinear; each center carries at most n lines through it; S = points on
some line of every pencil. Claims: (a) |S| = O(n + n²/M) with an absolute constant; (b) with 9n pencils
(indeed any number) one can have |S| ≥ 2n − 1.

Source: S. Fadnavis, MathOverflow 73734 (asked 2011-08-26; question, comments read via the Stack
Exchange API; no answers): 9n pencils through "non-collinear points", at most n lines each — is |S| =
O(n)? In a comment (2011-08-28) she asks whether 9n pencils allow |S| ≥ cn for some c > 1. The entry
reads "non-collinear" as "not all collinear", as does the Lean statement on Left to Solve
(`¬ Collinear ℝ (Set.range p)`). The 2n − 1 example uses 9n − 1 collinear centers, so it answers the
comment only under that reading; the proof file now says so. The catalog/ranking row already restricts
the claim to the variable-M extension and the construction; that matches what is proved. No Lean
badge in this repository (the external Lean proofs cover only M = 9n).

## 2. Correctness

Read in full; the incidence estimates checked step by step:
- Reductions: n² + n bound via two centers on a line missing a third ✓ (excludes infinite S);
  restriction to n centers containing a noncollinear triple when M > n ✓; centers removed (≤ M ≤ n) ✓;
  MN ≤ Σ k_ℓ s_ℓ (each pair (center, common point) is charged to the pencil line through both) ✓.
- Heavy line (r ≥ δM centers on ℓ₀): the r pencils' lines other than ℓ₀ are distinct across centers,
  each point off ℓ₀ gives r incidences with ≤ rn lines; ST gives rN₀ ≤ C((rnN₀)^{2/3} + rn + N₀); for
  r ≥ 2C this yields N₀ = O(n + n²/r) ✓; r < 2C forces M < 2C/δ, covered by n² + n ✓; ≤ n points on ℓ₀
  via an off-line center ✓.
- Light case (K < δM): weight-1 lines ≤ Mn, ST ✓; dyadic groups L_q = O(M²/q³ + M/q) (rich-line ST,
  small q by the pair count) ✓; per-group bound q(N^{2/3}L_q^{2/3} + N + L_q) and its expansion ✓;
  geometric sums give N^{2/3}((Mn)^{2/3} + M^{4/3} + M^{2/3}K^{1/3}) + Mn + M² + M ln 2M + KN ✓. The
  lone C·N term from the weight-1 lines is not mentioned separately but is dominated by KN since K ≥ 1,
  and KN ≤ δMN is absorbed ✓. For M ≤ n: M^{4/3}, M^{2/3}K^{1/3} ≤ (Mn)^{2/3} and M² + M ln 2M = O(Mn) ✓;
  MN ≪ (MnN)^{2/3} + Mn gives N = O(n + n²/M) ✓.
- Construction: checked by hand and by an exact rational script (one center (0,1), 9n − 1 centers
  (−k, 0)): exactly 2n − 1 common points for n = 2, 3, 5, 8 ✓.

The Szemerédi–Trotter theorem (Combinatorica 3 (1983) 381–392; the linked PDF opens) is used in its
standard form I ≤ C((PL)^{2/3} + P + L) and its rich-line corollary; hypotheses (distinct points,
distinct lines) hold where it is applied.

## 3. Edge cases and hypotheses

n ≤ 2 and bounded M handled by n² + n. Collinear subfamilies are allowed throughout; all-collinear
centers are excluded (S can be infinite). The bound is not claimed sharp.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Szemerédi–Trotter 1983 | incidence bound, rich-line form | linked PDF opened (title page) |
| Left to Solve record mo-73734; PRs #174012, #173222 (lefttosolve2/open-math-agents) | prior work (M = 9n) | record page read; both PR heads fetched with git; statements and proof outlines read (not built); PR timestamps from the GitHub search API |
| Roche-Newton–Warren arXiv:1805.09188 (added) | context: 4-pencil bounds, m pencils | opened, intro and §5 read |
| Alon–Ruzsa–Solymosi arXiv:1802.06405 (added) | context: Ω(n^{3/2}) for 4 pencils | via Roche-Newton–Warren's abstract only |

## 5. Prior work

- Lean: Left to Solve record mo-73734 shows "Proof accepted · statement being verified", credit
  2026-12-05. GitHub: PR #111485 (statement, merged 2026-12-01 19:18 UTC); **PR #173222 (julianibarz,
  opened 2026-12-01 19:40:01 UTC, not merged)** and **PR #174012 (xor2k, opened 2026-12-01 20:51:55
  UTC, merged 2026-12-05 03:41:02 UTC)**, both with complete Lean proofs (no `sorry`) of
  `OMA.S_mo_73734.main`: ∃ C, |S| ≤ C·n for 9n pencils with injective, not-all-collinear centers
  (#174012 with C = 4·10⁷). Both proofs are specific to 9n centers; neither contains a variable-M
  statement or a lower construction. These records are public before 2 December 2026, so the entry's
  M = 9n headline is a known result; the entry's header dated it "Dec 5" (the merge date), now
  corrected. The body's statement that the record "was marked open when checked" was removed.
- Literature: the closest published line of work is Rudnev's question on m-rich points of m
  n-pencils (Chang–Solymosi O(n^{2−δ}) for four pencils; Alon–Ruzsa–Solymosi Ω(n^{3/2});
  Roche-Newton–Warren O(n^{11/6}) and Ω_m(n^{3/2}) for m pencils in general position). With centers in
  general position, the O(n + n²/M) bound is the standard ST bound for M-rich points of Mn lines; the
  entry's addition is allowing arbitrary collinear subfamilies. Web search: 1 query (found the pencil
  literature). arXiv API rate-limited (one query failed).
- Zenodo (sort=newest): "73734" (6, unrelated), pencils AND "concurrent lines" AND intersection (0),
  "intersection of pencils" (0), pencils AND lines AND "Szemerédi–Trotter" AND common (0), Fadnavis AND
  pencils (0), pencils AND lines AND common AND points AND incidence (1, unrelated), pencil AND "at most
  n lines" AND centers (0), MathOverflow AND pencils (2, Z. He, unrelated algebraic pencils).
  review/ZENODO-OVERLAPS.md has no row for this ID.

Classification NEW-EXTENSION: extends the M = 9n result of the Lean pull requests (public 1 Dec 2026)
to all M with the n²/M term, and adds the 2n − 1 construction.

## 6. Reproducibility

No computation in the proof and none bundled. My construction check was a scratch script (exact
rationals, < 1 s); nothing added.

## 7. Changes made

- b803dfb [Wave 47.1] Correct the Lean-proof credit date and add prior-work context

## 8. Open gaps and coordinator requests

- `catalog.tsv` scope column, replace "(original M=9n O(n) problem already solved in Dec 5, 2026 Lean PR #174012)" by "(original M=9n O(n) problem already proved in public Lean pull requests opened 1 Dec 2026)"; same change in the RANKING.md blurb.
- `catalog.tsv` credit column, replace the first sentence by: "[Demoted before release: parent solved] Public Lean pull requests #173222 and #174012 of lefttosolve2/open-math-agents (opened 2026-12-01 19:40 and 20:51 UTC; #174012 merged 2026-12-05) already proved the original M=9n O(n) claim on MO 73734."
- Rank 255 is appropriate (the general-position case is a textbook ST corollary; the collinear-subfamily handling is the real content).
