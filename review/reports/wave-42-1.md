---
id: Wave 42.1
rank: 70
path: self-posed/wave-42-1-prescribed-size-solvable-group-tiling/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — self-posed sharpening of Sahay's MO 481931; nearest is the greedy 1/k bound of Rodgers–Sahay (arXiv:2506.14219, Lemma 5)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean statements match the ranked theorem (exact-size packing of density ≥ 1/3 from any solvable subgroup of order ≥ s, sharp on F_3^d); fixes were the overstated status of the parent MO problem and precise citations.
---

## 1. Statement reviewed

For a finite group G with a solvable subgroup H and an integer 1 ≤ s ≤ |H|, there are A, B ⊆ G with
|A| = s, the left translates bA (b ∈ B) pairwise disjoint and |BA| ≥ |G|/3; and for every c > 1/3
there is (G, s) with G solvable (G = F_3^{d+1}, s = 3^d+1) where no such packing has |BA| ≥ c|G|.
Self-posed follow-up to MO 481931 (Sahay, Nov 2024, fetched: asks for δ-approximate tilings of
size ≈ log₂|G| in families of groups, and for names). Companion claims (prime-restricted constants;
Pyber corollary for s ≤ exp(c√log N)) are not ranked and not in Lean.

**Lean.** SCOPES.md row → `KiwiLean/Wave42_1.lean`. Statements read:
`exact_card_translate_packings (H : Subgroup G) [IsSolvable H] (1 ≤ s) (s ≤ |H|) : ∃ A B : Set G,
|A| = s ∧ (pairwise disjoint b•A) ∧ |G| ≤ 3|B*A|` and `one_third_is_sharp_for_sets (c > 1/3) : ∃ d s,
1 ≤ s ≤ |F_3^{d+1}| ∧ ∀ A B, |A| = s → disjoint translates → |B*A| < c|G|`. These are exactly the
ranked theorem (sharpness is stated over the solvable groups F_3^{d+1}, as claimed). Badge ✅ and
the "Checked scope" text are accurate. No mismatch.

## 2. Correctness

`Lean` basis: proof not re-read line by line; read for coherence with the Lean statements. I also
checked by hand the two inequalities of the unformalized prime-restricted section:
t(r−1)/p ≥ 1/3 and 2(r−1)t − (p−1) ≥ (r−2)(t−1) ≥ 0 given p ≤ r(t+1)−1 (expanding:
2(r−1)t − r(t+1) + 2 = (r−2)(t−1)); and the F_p^d sharpness via independence number ⌊p/2⌋ of a
p-cycle. Both OK. Pyber corollary: s ≤ 2^{c√log N} ≤ order of an abelian (so solvable) subgroup — OK.

## 3. Edge cases and hypotheses

s = 1 or s a chain order: exact tiling (density 1). r = p (s close to |L|): t = 1, density
s/(ph) > (p−1)/p ≥ 1/2. p = 2: r = 2, t = 1, density > 1/2. Normality of L in G not needed (left
coset transversal) — consistent with the Lean `amplify` lemma.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 481931 (Sahay 2024) | parent question | opened (API) |
| Left to Solve mo-481931 / PR 143095 | parent "already settled" | page opened: Lean-accepted 2026-12-03, **statement check pending**; GitHub not reachable. Original wording "already settled by public Lean PR 143095" softened accordingly |
| Rodgers–Sahay arXiv:2506.14219 (added) | application; Lemma 5 greedy N/k² translates | opened, §2 read |
| Pyber, How abelian is a finite group? (1997; 2nd ed. 2013 pp. 409–423) | abelian subgroup ≥ 2^{c√log N} (corollary only) | Crossref metadata + secondary statement (search result); chapter not opened |

## 5. Prior work

Queries: web search "finite group packing disjoint translates set of prescribed size density at least
1/3 solvable composition series"; "'approximate tiling' finite groups Sahay log |G| translates
disjoint arXiv"; arXiv API `abs:"disjoint translates" AND abs:"finite group"`, `abs:"approximate tiling"
AND abs:group`, `abs:translates AND abs:packing AND abs:"finite groups"`, `abs:tiling AND
abs:"finite groups" AND abs:translates`; MO 481931 linked question 483398 (Sahay, element orders;
its body gives the cyclic-subgroup construction). Closest: Rodgers–Sahay Lemma 5 (density ≥ 1/k for
any k-set) and the cyclic interval example in the MO question. No prescribed-size uniform constant
found. `NO-EARLIER-MATCH` (negative search; ingredients standard).

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave42_1Closure.lean` packages the actual-set prescribed-size packing and sharpness statements. `formalization/replays/check-wave42-1.sh` now rebuilds both modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 11 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE42-1-SCOPE.md`.

No computation is used.

## 7. Changes made

- f91d09c [Wave 42.1] Correct parent-problem status, cite Rodgers–Sahay and Pyber precisely
- (this commit) [Wave 42.1] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. Suggested `catalog.tsv` scope/credit column replacement: "Prescribed-size sharp one-third
theorem (parent near-logarithmic MO 481931 has a Lean-accepted proof, PR 143095, statement check
pending; application in Rodgers–Sahay arXiv:2506.14219)." Rank 70: the argument is short and
elementary (composition series + interval in a cyclic quotient); if anything it looks slightly high,
but I do not request a move.
