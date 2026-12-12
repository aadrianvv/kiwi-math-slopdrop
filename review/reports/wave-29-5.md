---
id: Wave 29.5
rank: 147
path: self-posed/wave-29-5-recovering-permutation-cycles-from-symmetric-powers/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — closest Caballero–Villamizar arXiv:2605.27214 (forward fixed-point formula, order preservation for K=S_k); G-set part an instance of linear equivalence (Webster math/0610205)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The triangular recovery of the cycle type of σ from that of its induced action on X^k/K (any K ≤ S_k) and the C2×C2 pair of non-isomorphic G-sets with isomorphic even symmetric powers are correct; edits add the missing scope line, conventions, the source problem's wording and numbering, and credits (Caballero–Villamizar Thms 2.1, 3.3; Burnside; Webster).
---

## 1. Statement reviewed

For k ≥ 1, K ≤ S_k, finite nonempty X and σ ∈ Sym(X): the cycle type of σ̄ on X^k/K determines
the cycle type of σ (hence |X|); elementwise, equal induced permutation characters imply equal
permutation characters; but for G = C2×C2 the G-sets G/1 ⊔ 2·G/G and ⊔_i G/J_i are
non-isomorphic while their symmetric k-multiset sets are isomorphic for every even k.
Source context: Astaiza et al., arXiv:2309.13741 (opened; arXiv v1 numbers the question
Problem 8.4: "How are the cycle decompositions of a permutation and its symmetric tensor powers
related?"; Problem 8.1 in v1 is about tensor products of distinct graphs — the entry's
"Problem 8.1" follows the published numbering as cited by Caballero–Villamizar), and
Caballero–Villamizar arXiv:2605.27214 (opened). The entry is self-posed; it is a converse, not
an answer to the forward question, and says so. The header had no Scope & Prior-Work Credit line;
added.

## 2. Correctness

Targeted read of the whole file; checked in full: formula (1) (pairs (x, π) with σ^d x = πx;
a fixed orbit contributes |orbit|·|stabilizer| = |K|; per π-cycle of length r the condition
σ^{dr}x_i = x_i); ord σ̄ = ord σ via constant tuples; a_{jd} = a_{gcd(jd,L)}; in decreasing
divisor order every index gcd(jd,L) is d or an already-recovered strict multiple; P_d has
nonnegative coefficients and the term a_d^k/|K| (k ≥ 1), so it is strictly increasing on
[0,∞) and the solution is unique; Möbius inversion. Counterexample: marks of X and Y at the
trivial subgroup (6, 6), at each J_i (2, 2; G abelian so J_i fixes G/J_i pointwise and no
point of G/J_j, j ≠ i), at G (2, 0); restrictions to proper subgroups isomorphic, hence also
after Sym^k; G-marks of Sym^k: 1/((1−z)^2(1−z^4)) and 1/(1−z^2)^3, ratio (1+z)^2/(1+z^2) =
1 + 2z/(1+z^2) recomputed; even coefficients agree (checked k = 2: 3 = 3; k = 4: 6 = 6), odd
differ (k = 1: 2 vs 0). Table of marks determines G-sets (Burnside). No error found.

## 3. Edge cases and hypotheses

k ≥ 1 needed for the identity term a_d^k; X nonempty; K = 1 (ordinary tensor power) and
K = S_k (multisets) both covered; |X| itself is recovered (a_L = |X|), so injectivity holds
across all |X|. For odd k the two G-sets give different marks at G, consistent with the claim
being made only for even k.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Astaiza et al., arXiv:2309.13741 (Series A: Math. Sci. 36(3) (2026) 13–35) | source question | arXiv v1 PDF opened, §8 read (numbering 8.4 in v1); journal reference from Caballero–Villamizar's bibliography |
| Caballero–Villamizar, arXiv:2605.27214 | Thm 2.1 (order), Thm 3.3 (fixed points), Thm 4.1 | PDF opened, theorems and proofs read |
| Burnside / Pólya (formula (1)); Burnside table of marks | standard | classical; proof of (1) given in file and checked |
| Webster, arXiv:math/0610205 (added) | context: linearly equivalent G-sets exist iff G non-cyclic (Cor. 2.4) | PDF opened, §2 read |

Original "Prior-art boundary" paragraph (replaced): "Equation (1) is ordinary commuting-action
cycle-index enumeration; Caballero–Villamizar's direct forward formulas and the standard Möbius
relation are prior. The new candidates are the monotone inverse for any fixed coordinate subgroup
and the character-versus-G-set reconstruction distinction with the explicit equal even-power
example. Exact-term searches including the cited source and public GitHub/Lean did not locate
these inverse statements; no priority certification is implied."

## 5. Prior work

Zenodo API (newest first): `"symmetric tensor power"` (1 hit, unrelated physics note by He),
`title:("symmetric tensor")` (7, unrelated), `title:(symmetric AND tensor AND permutation)`,
`title:(symmetric AND powers AND permutation)`, `title:(symmetric AND power AND cycle)`,
`title:(multiset AND permutation AND cycle)`, `"2605.27214"` (0 each); free-text `"symmetric
tensor powers" permutation cycle`, `Caballero Villamizar`, `Astaiza`, `"symmetric power"
permutation "cycle type" determines`, `"linearly equivalent" G-sets symmetric powers`, `"cycle
type" multisets permutation reconstruct` (top 25: nothing relevant). arXiv API by date:
`abs:"symmetric tensor power" AND abs:permutation` (only Caballero–Villamizar),
`abs:"symmetric tensor powers of graphs"` (Astaiza et al.), `abs:"symmetric power" AND
abs:"cycle type"` (0), `abs:"cycle index" AND abs:"symmetric power"` (0), `abs:"linearly
equivalent" AND abs:"G-sets"` (Webster). MathOverflow search API: `cycle type symmetric power
permutation`, `action on k-subsets determines cycle type`, `linearly equivalent G-sets symmetric
power` (nothing relevant). No citing paper of Caballero–Villamizar found. Classification
NO-EARLIER-MATCH: the inverse is elementary but not found stated; ingredients now credited.

## 6. Reproducibility

Pure proof; nothing bundled or needed. Added a one-line Reproducibility section.

## 7. Changes made

- a4e42e1 [Wave 29.5] Add scope line, conventions and prior-work credits

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column (currently empty): "Forward direction for K = S_k: Caballero–Villamizar, arXiv:2605.27214 (order, Thm 2.1; fixed points, Thm 3.3; single-cycle s-cycles, Thm 4.1); formula (1) is the standard Burnside/cycle-index count; non-isomorphic G-sets with equal permutation characters exist for every non-cyclic G (Webster, arXiv:math/0610205). Retained: the triangular inverse for every coordinate subgroup K and the explicit C2×C2 pair with isomorphic even symmetric powers."
- Rank 147: the result is a short elementary converse; the rank looks if anything slightly high, but no change is requested.
