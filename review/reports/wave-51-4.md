---
id: Wave 51.4
rank: 85
path: results/enumerative-combinatorics/wave-51-4-datko-pawlik-roots-of-binary-shuffle-squares/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Datko–Pawlik Conjecture 1 (Symmetry 2025) unproved elsewhere; proof is a short transfer from He–Post arXiv:2512.12077 Thm 1.2 plus Datko–Pawlik's 00110011 witness and product bound
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The deduction of Datko–Pawlik's Conjecture 1 (proportion of unique-root binary shuffle squares is o(n^{-1/15})) and of 2^{⌊n^δ⌋} typical roots (δ < 1/16) from He–Post's density theorem is correct; only expository additions were made.
---

## 1. Statement reviewed

Let i(n) be the number of binary shuffle squares of length 2n with exactly one root (common word,
not partition) divided by the number of binary shuffle squares of length 2n. Claim: i(n) =
o(n^{−1/15}); and for each fixed 0 < δ < 1/16, a uniform random binary shuffle square of length
2n has ≥ 2^{⌊n^δ⌋} distinct roots with probability 1 − o(1). Source: Datko–Pawlik, *Roots of
Binary Shuffle Squares*, Symmetry 17(2):305 (2025), §3 (opened, MDPI full text): "A shuffle
square is called explicit if it has only one root", i(n) = h(n)/(number of shuffle squares),
Conjecture 1: lim i(n) = 0. The entry answers Conjecture 1 exactly, with a rate, and adds the
multiplicity statement. Scope line accurate.

## 2. Correctness

Read every step. Part 1: eligibility indicators are i.i.d. Bernoulli(2^{−9}) (the guard pair
makes the prefix parity fair given all earlier bits; T independent) — correct; Chebyshev gives
O(1/M). Each flank is a uniform word of even length Θ(n), so P(flank even-weight but not a
shuffle square) = 1/2 − P(SS) = o(n^{−1/15}) by He–Post Thm 1.2; Markov on the number of
unusable windows gives o(n^{−1/15}) without independence. On the good event the whole word,
if a tangram, splits as flank·T·flank with both flanks tangrams (T has four 1s) hence shuffle
squares; two roots via 0011/0101 at fixed positions. Division by P(SS) → 1/2. Part 2: prefix
parities at even positions are i.i.d. fair (bijection from increments); m·2^{−L} ≤ n^{δ−4};
windows disjoint since n/m ≥ n^{1−δ} ≫ log n; the union bound is over ≤ mL² deterministic
factors of half-length Θ(n/m), using the unconditioned uniform bound from Part 1 (a function of
the half-length only); exponent check δ − (1−δ)/15 < 0 ⇔ δ < 1/16. Root distinctness from fixed
root lengths per factor. No issue found.

## 3. Edge cases and hypotheses

Tangram = even multiplicity of every letter (Datko–Pawlik §1), equivalent for even-length
binary words to an even number of ones, as used. Being a shuffle square implies tangram, so
conditioning is legitimate. Statements are asymptotic only; no claim for small n.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Datko–Pawlik, Symmetry 17(2):305, doi 10.3390/sym17020305 | Conjecture 1, definitions, witness 00110011 (Table 5), product bound R_W ≥ ∏R_{W_i} (proof of Prop. 3) | opened (MDPI HTML), relevant parts read |
| He–Post, arXiv:2512.12077, Thm 1.2 | |S_2(n)| = (1/2 − o(n^{−1/15}))2^{2n} | opened (PDF), statement read |
| OEIS A384728 | distinction (maximizing roots) | opened |

## 5. Prior work

Queries: arXiv API `all:"shuffle squares"` sorted by date (newest: 2610.07828, 2610.02262 on
smooth/differentiable words — abstracts read, unrelated to roots); web search "explicit shuffle
squares Datko Pawlik conjecture roots binary shuffle squares proof"; OEIS A384705, A384728; He–Post
full text grepped for roots/Datko/explicit (no mention). No proof of Conjecture 1 found.
Classification NO-EARLIER-MATCH; the entry correctly presents it as a short transfer from the
deep He–Post theorem.

## 6. Reproducibility

No computation; none bundled; noted in the proof file.

## 7. Changes made

- e31821b [Wave 51.4] Add source statement, prior-work summary and campaign header
- (this commit) [Wave 51.4] Add review report

## 8. Open gaps and coordinator requests

None. Rank 85 looks reasonable (short argument; the depth is in He–Post, which is credited).
