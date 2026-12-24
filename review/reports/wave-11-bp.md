---
id: Wave 11.B'
rank: 168
path: results/enumerative-combinatorics/wave-11-bp-catalan-descent-panel/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — descent refinement of the Troyka–Vatter univariate theorem (PP2025 talk), built on the ABRV (2019) panel encoding
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: For every nonempty finite set of word patterns, the size–descent generating function of the avoiding Catalan words is rational; the argument (ABRV panel encoding plus a regular test of original-position order of marked letters) is sound, and no earlier work containing the descent refinement was found.
---

## 1. Statement reviewed

Catalan words (positive convention: w₁ = 1, w_{i+1} ≤ w_i + 1), classical word-pattern containment
(order- and equality-isomorphic subsequence). Claim: for every nonempty finite set R of nonempty words,
Σ_{w∈C(R)} x^{|w|} y^{des(w)} is rational; also with variables for maximum letter, last letter and
counts of positions satisfying fixed unary first-order formulas (position order, letter order/equality).

Source: Troyka, "The number of Catalan words avoiding a finite set of patterns has a rational generating
function", Permutation Patterns 2025 (7 June 2025), slides PDF fetched and read in full. The last
slide asks: "Can our proof of rationality be adapted to prove the rationality of the bivariate generating
function tracking descent number?" The univariate theorem (T. & Vatter 2025+) is stated for nonempty
finite R ⊆ C. The entry answers the question for the same family (and allows R to contain non-Catalan
words, a harmless generalisation). Zero- vs one-based conventions differ only by a shift. The entry had
no Statement section with definitions; I added one, plus a scope line in the header. No Lean badge.

## 2. Correctness

Read the whole argument; checked in full against ABRV's paper (arXiv:1602.00672v3, §§4–7 read):
- Reduction: for p ∈ R of length c, every shift of (12⋯c)^c contains p (take the i-th letter from the
  i-th block at p_i's rank), so C(R) ⊆ L_c^∞ (ABRV §4: SAC words avoiding all shifts of (12⋯c)^c);
  Catalan words are exactly the SAC words starting with 1. c = 1 gives only the empty word. ✓
- Encoding facts recalled in the entry checked against ABRV §5: only value-1 letters carry decorations;
  original value = panel index j + panel letter h (each split subtracts 1 from the remainder); < c large
  factors per level, hence < c right arrows in p_j and < c left arrows in p_{j+1}; inverse split map
  (initial non-left piece before p_j, the i-th left-started piece after the i-th right letter of p_j)
  matches ABRV p. 13–14. ✓
- New ingredient (original-position order of k named tokens): reading panels from high to low, the
  state is the filtered remainder r_{j+1} (named tokens and the < c active left arrows, which are exactly
  the left letters of p_{j+1}) plus the filtered p_j (names, left and right arrows, < 2c + k tokens).
  The split-and-insert rule on the filtered lists reproduces the filtered order of r_j, because only
  arrows act as cut or attachment points and deleting other tokens preserves relative order. Bounded
  state, so regular (reverse reading preserves regularity). ✓
- Numerical order: compare j + h with j' + h'; once the panel gap is ≥ c the panel order decides (h, h' ∈
  [1, c−1]). ✓
- Closure under Boolean operations and projection of names (with exactly-once mark conditions) is the
  standard Büchi–Elgot–Trakhtenbrot construction, so pattern avoidance, "first letter is 1", Succ, and
  the descent annotation D are regular. The annotation is unique per valid encoding. ✓
- Counting: unambiguous (deterministic) automaton, weights x / xy per letter token, 1 per #. Number of #
  equals max letter m ≤ n, so no #-only cycle survives trimming; the #-matrix is nilpotent and
  u(I − A(x,y))^{-1}v is a rational function. ✓ Max-height (z per #) and last-letter (t per # before the
  last token, t^h on it) weights recomputed. ✓
No error found. The write-up is terse (no automaton is exhibited); confidence medium for that reason only.

## 3. Edge cases and hypotheses

Empty word handled separately; c = 1; R may contain words that are not Catalan words (they are still
contained in a shift of (12⋯c)^c, so the reduction applies). Infinite bases are explicitly not claimed
(Troyka–Vatter's antichain shows some infinitely based classes are non-rational).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Troyka, PP2025 slides | question; univariate theorem; reduction to C((012⋯a)^b) | opened and read in full |
| Albert–Brignall–Ruškuc–Vatter, Eur. J. Combin. 78 (2019) 44–72, arXiv:1602.00672 | L_c^∞, η_c, inverse split map (Prop. 6.1), regularity of L^η_c (Prop. 6.3) | opened; §§4–6 read |
| Büchi–Elgot–Trakhtenbrot (added) | FO-definable string sets are regular | standard |
| Baril–Kirgizov–Vajnovszki, Discrete Math. 341 (2018) 2608–2615, arXiv:1803.06706 (added) | context: descent GFs for length ≤ 3 | metadata (Crossref) and abstract |
| Baril–Ramírez, Adv. Appl. Math. 149 (2023) 102551, arXiv:2302.12741 (added) | context: descent GFs for pairs of relations | metadata and abstract |
| Baril–Mansour–Ramírez–Shattuck, preprint 2024 | context: conjecture; length-4 descent GFs | could not locate; cited as in the talk |

## 5. Prior work

arXiv API (newest first): `au:Troyka` (12, no Catalan-word paper), `au:Vatter` (25, none on Catalan
words, including 2602.16355 "assortment of problems": grep for "Catalan word"/"Troyka" empty),
`abs:"Catalan words"` (22; Baril et al., Shattuck, Mansour–Shattuck, Prodinger — all explicit small
patterns or statistics), `abs:"Catalan words" AND abs:descent` (5: BKV 2018, Baril–Khalil–Vajnovszki,
Baril–Ramírez 2023, runs/peaks, flattened), `abs:"Catalan words" AND abs:rational`, `…"finitely based"`,
`…antichain` (0), `abs:"panel encoding"` (only ABRV). Zenodo API: `description:"Catalan words"` (4),
`description:"Catalan word"` (2), `"Catalan words" "finitely based"` (12, none relevant),
`description:"panel encoding"` (0), `description:"Troyka"` (2, unrelated), `description:Catalan AND
description:"regular language"` (0), `title:Catalan AND title:rational` (2, unrelated),
`description:"Permutation Patterns 2025"` (1, unrelated). Web search (two queries) found no
Troyka–Vatter paper and no descent-refined general result. No MathOverflow/OEIS object applies (no
specific sequence).

Classification NEW-EXTENSION: the univariate theorem is Troyka–Vatter's (talk only), the encoding and its
regularity are ABRV's; the entry adds the descent (and FO-statistic) refinement, whose new ingredient is
the regular original-position-order test. Special-case descent GFs (length ≤ 3, pairs, length 4 per the
talk) are explicit computations, not the general statement.

## 6. Reproducibility

No bundled computation; pure existence proof. Noted in a new Reproducibility section.

## 7. Changes made

- 276978d [Wave 11.B'] State the theorem and credit Troyka-Vatter, ABRV and descent special cases

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit/scope column: "Does Catalan-word pattern-avoidance rationality persist after marking descents? — Yes for every nonempty finite basis. Univariate theorem: Troyka–Vatter (announced PP2025, no preprint located); panel encoding and its regularity: Albert–Brignall–Ruškuc–Vatter, Eur. J. Combin. 78 (2019). New here: a regular test of original-position order on the panel encoding, giving the descent refinement."
- `RANKING.md` blurb: "Does Catalan-word pattern-avoidance rationality persist after marking descents? — Yes for every nonempty finite basis, via a regular original-order test on the ABRV panel encoding. Univariate theorem: Troyka–Vatter (talk, PP2025)."
- Rank 168 looks reasonable.
