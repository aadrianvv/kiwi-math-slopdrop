---
id: Wave 35.6
rank: 229
path: partials/wave-35-6-de-bruijn-erdos-for-words-linear/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — closest: Huynh's MO answer 511061 (Ω(√p), May 2026; Ω(p^{2/3}) edit 11 Dec 2026, later record)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: Any family of m words of length ≤ p in which every ordered letter pair occurs as a subsequence of exactly one word has p ≤ 500m; the spectral argument checks out step by step, so with Chow's p−1 construction the minimum is Θ(p); a mislabelled answer link was fixed.
---

## 1. Statement reviewed

Alphabet of p ≥ 3 letters; F = m words, each of length ≤ p; every ordered pair (x,y), x = y allowed,
is a subsequence of exactly one word (possibly several times within it). Claim: p ≤ 500m. Source:
martin, MathOverflow 511038 (6 May 2026; question body read via the Stack Exchange API): "how can I
find a minimal set F of words of length at most p such that every two-letter word appears as a
subsequence in exactly one of the words". The entry uses the permissive reading (once per word not
required), which is the reading of the accepted-style answers (Chow, martin) and is the one under
which Fedor Petrov's "≥ p words" comment fails (Petrov's comment assumes the stricter reading; Chow's
p−1 construction beats it). The entry determines only the order Θ(p), not the minimum; the scope
line says so. No Lean badge.

## 2. Correctness

No computation; the verdict rests on my read. Every step was checked:
- §1: |A_x ∩ A_y| ∈ {1,2}; intervals overlap in w ⇔ w supplies both orders; supports of size ≥ 2
  (one-word letter forces length ≥ p+1); distinct supports (each other letter occurs ≥ 2 times in the
  two common words, x and y ≥ 3 each, total ≥ 2p+2 > 2p) ✓; support-size-2 letters form a
  pairwise-intersecting family of 2-sets, hence ≤ max(m−1,3) ≤ m for m ≥ 3 ✓.
- §2: K has unit diagonal and entries −w_xw_z exactly on overlap pairs, rank ≤ m+1 ✓. For letters of
  one word w, K[S] is congruent to G − J (G Gram of A_x∖{w}), so at most one negative eigenvalue ✓.
  Sweep: letters with disjoint intervals in a common word have intersection 2 (entry 0), so
  E ("ending ≤ a") and R ("starting > a") are K-orthogonal; K[E] non-PSD forces K[R] PSD; L ∪ R is
  a direct sum of PSD blocks; the remaining letters all contain a ✓.
- §3: random 2-colouring keeps ≥ (q−1)/2; halving in red then blue blocks gives t ≥ (q−1)/8 ✓.
  PSD block I − M_w ⇒ λ_max(M_w) ≤ 1 = spectral radius (Perron–Frobenius for nonnegative symmetric)
  ⇒ ‖M_w‖_F² ≤ |S_w| ✓. Overlapping block: every pair in S_w is an overlap pair charged to w, so
  v_wv_wᵀ cancels it exactly; diagonal ≤ 1 + 2 ✓; rank ≤ m+1+|A_y| ≤ 2m+1 ✓.
- §4 (the step most likely to hide a gap, checked in full): letters through one point of a
  non-anchor word have pairwise disjoint A_x∖{w}; all but the (≤1) point letter have home w; a
  single-word intersection with y must be y's home, used by ≤ 1 such x; so 2|X| − 2 ≤ r_y (each bad
  x still contributes ≥ 1 disjoint anchor word) ✓. Charging to the later left endpoint gives
  ≤ |X|−1 ≤ r_y/2 partners with w_z² ≤ 1/(r_y−2) (minimality of r_y among retained letters), so
  ≤ w_x²(r_y/2+1)/(r_y−2) ≤ (5/2)w_x² (decreasing in r_y, equality at 3) ✓; r_x w_x² ≤ 3 ✓; ×2 for
  symmetry: 15t ✓. Supports of the three off-diagonal contributions are disjoint (unique charging
  word; anchor pairs among retained letters lie inside one block) ✓.
- Conclusion: t² ≤ (tr Y)² ≤ rank(Y)‖Y‖_F² ≤ (2m+1)·26t, q ≤ 8t+1 ≤ 416m+209, p ≤ q+m ≤ 417m+209
  ≤ 487m for m ≥ 3 ✓. Degenerate cases q = 0 and t = 0 handled ✓.

The writeup is terse (e.g. §4 uses "letters" for retained letters, and the count 2|X|−2 needs the
remark that bad letters still use one anchor word each) but each step is correct as written.

## 3. Edge cases and hypotheses

p ≥ 3 needed only for m ≥ 3 (used to absorb the constant). Known minima (Peter Taylor's comments:
4, 3, 4, 4 words for p = 2, 3, 4, 5) are consistent with the structural lemmas (e.g. p = 3: supports
form a triangle).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Huynh, MO answer 511061 | credit (support intersections, distinct supports, Ω(√p)) | read in full incl. revision history (API) |
| Chow, MO answer 511112 | p−1 upper construction (for Θ(p)) | read; construction described there |
| martin, MO answer 511059 | p-word construction (credit) | read |

The entry's link labelled "Huynh's public answer" pointed to 511059, which is martin's answer;
fixed to 511061.

## 5. Prior work

MathOverflow: question, all three answers, all comments and revision histories via the Stack
Exchange API. Huynh's answer: Ω(√p) (rev. 1, 7 May 2026); revision 12, **2026-12-11 15:54 UTC**,
adds an Ω(p^{2/3}) proof (counting plus a rank bound on singletons) — after the public release, a
later record, and weaker than linear. Zenodo (`sort=newest`): `"de Bruijn-Erdos" AND words` (0),
`"Bruijn" AND subsequence AND words` (1, unrelated permutation note), `"511038"` (0), `"two-letter" AND
subsequence` (3, unrelated), `"Bruijn-Erdős" AND word` (0), `subsequence AND "exactly one" AND words
AND alphabet AND "lower bound"` (0), `"subword" AND "exactly one word"` (0), `Erdos AND Bruijn AND
subwords` (0), `"MathOverflow" AND "Bruijn"` (3, unrelated). arXiv API: `abs:"Bruijn" AND
abs:subsequences` (12, none relevant), `abs:"subsequence cover"` (incl. "Subsequence Covers of Words",
2509.05827: a different notion), others 0. Web search (one query): nothing relevant. No OEIS sequence
(only p ≤ 5 values exist). Classification NO-EARLIER-MATCH: the linear bound and the Θ(p) order are not
in any located work; distinct supports and the intersection lemma are Huynh's (now credited).

## 6. Reproducibility

No computation in the proof and none bundled. Nothing added.

## 7. Changes made

- e7d0f14 [Wave 35.6] Add statement and prior-work section; fix Huynh answer link

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` credit column (currently empty): "Ω(√p), intersection and distinct-support lemmas: Huynh, MO answer 511061 (May 2026; an Ω(p^{2/3}) edit of 11 Dec 2026 is a later record); p−1 construction: Chow, MO answer 511112; p-word construction: martin. Retained scope: the linear lower bound m ≥ p/500, hence Θ(p)."
- Rank 229 looks appropriate.
