---
id: Audit D7
rank: 1839
path: results/posets-and-topology/audit-d7-determinant-sperner-mo288872/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 288872 and its MSE twin have no answers; Left to Solve (2026-11-28) refuted only the permanent version; seed is Huh–Schröter–Wang Example 2
replay: formalization/replays/check-audit-d7.sh — strict 25-module cold replay, 21 allowed-axiom reports
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean's `rational_determinant_minor_not_sperner` is exactly the ranked existence claim; fixes were a pointer to a nonexistent entry "Wave42.7", a precise HSW citation, and added statement / prior-work / reproducibility sections.
---

## 1. Statement reviewed

There exists a rational (hence, after scaling, integer) matrix M such that the poset of pairs (I,J),
|I| = |J|, det M_{I,J} ≠ 0, ordered by I ⊆ I' and J ⊆ J', has an antichain strictly larger than every
rank. Source: MO 288872 (Teitler, Dec 2017, fetched via the API): "Let P be the collection of
nonvanishing minors of M, ordered by inclusion in the natural way … Does P have the Sperner
property?", entries "in your favorite field"; the same questions are asked for permanents. The
entry answers the determinant clause of Q2 negatively over ℚ; header and scope line say so
accurately and exclude Q1, Q3, permanents and other fields (the supporting file's char-2 and
all-fields remarks are explicitly not part of the ranked claim).

Lean (SCOPES.md row, badge ✅): `rational_determinant_minor_not_sperner (L) (hL : 2^23 ≤ L)` in
`formalization/KiwiLean/AuditD7/RationalWitness.lean` states, for the 15 × (5L+2) rational matrix
`rationalMat L`: (i) every layer {u : IsNonzeroMinor ∧ |u.1| = n} has strictly fewer elements than
the set `Cross`; (ii) `Cross` is an antichain for componentwise inclusion; (iii) every element of
`Cross` is a nonzero minor. `IsNonzeroMinor` requires a bijection between row and column sets
(equal size) and nonzero determinant. This is exactly the ranked existence statement. The Lean
witness is a different matrix (15-row integer seed with column replication) from the written
seven-fold series construction; the PROOF and the SCOPES "Checked scope" text both say so. No
mismatch.

## 2. Correctness

Basis `Lean`: proof not re-read line by line. Read §§1–3 for coherence with what Lean proves:
checked the seed counts 80/32/192/80 against HSW Example 2 (opened), the ratio A/B = 7·272/112 = 17,
rank 42 = 7·6 and 77 = 7·11 non-port elements, the dominant-term argument for entries 2^(2^s)
(distinct matchings give distinct exponent sums), the leading-minor ↔ basis correspondence, the
antichain size A + A(p'−q) and the crude bound 2^118·18 < 2^123 with L = 2^124. All coherent.

## 3. Edge cases and hypotheses

Grading by |I| is valid (Laplace expansion gives a nonzero (k−1)-minor below each nonzero k-minor),
so "rank" = minor size, including the empty minor at rank 0; Lean quantifies over all n. The
antichain is mixed-rank (sizes r−1 and r), separated by the distinguished row e₁.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 288872 (Teitler 2017) | source question | opened via API; 0 answers; comments read (realizable-matroid and [I|M] remarks, linking systems) |
| MSE 2568765 | original posting | found via API; 0 answers |
| Huh–Schröter–Wang, JEMS 24 (2022) 1335–1351, arXiv:1806.02675 | Example 2 counts; Def. 19/20, Thm 7 (supporting file) | opened and read §§1, 5; Example 2 = N₆² (Def. 20) confirmed; counts match |
| Left to Solve page mo-288872 | permanent refutation | opened: "3x4 matrix over F_3 … the determinant version is untouched" |
| lefttosolve2/open-math-agents PRs 42467, 38497, 225581 | permanent formalization | could not access (github.com unreachable from this environment) |
| "Wave42.7" | consistency remark | **does not exist** in the repository; pointer removed, original wording kept in the text |

## 5. Prior work

Queries: MO/MSE API searches "nonvanishing minors poset", "minors Sperner"; web searches "poset of
nonvanishing minors of a matrix Sperner property counterexample", "linking system OR nonsingular
submatrices poset Sperner antichain", "matroid independent sets poset Sperner positive correlation";
arXiv API abs search ("nonvanishing minors"/"nonzero minors" AND Sperner). Nothing addresses the
determinant poset; closest are classical non-Sperner geometric lattices (Dilworth–Greene, Canfield)
and the Left to Solve permanent result. `NO-EARLIER-MATCH`; the positive-correlation-to-antichain
transfer is the new ingredient.

## 6. Reproducibility

`python3 checks/direct-witness.py` → exit 0, 0.24 s, output
"15 x 3397 witness: antichain 137977020880625444; largest rank 137976170645410720". Script read:
exact Bareiss determinants over all row subsets and column-type subsets, copy multiplicities
L^(#mandatory)·(2 if optional); consistent with Lean's 956 L^5 vs 952 L^5. Not in
`replay-baseline.tsv` (added with the Lean work). SANITY-ONLY; documented in a new Reproducibility
section.

## 7. Changes made

- f275944 [Audit D7] Fix prior-work credit and remove pointer to nonexistent Wave 42.7
- b2043d4 [Audit D7] Add precise statement and reproducibility section
- (this commit) [Audit D7] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None. Archive request: the original agent should say what "Wave42.7" (strongly Rayleigh / determinant-squared
weighted results) referred to, if anything. The current `integration/ranking.tsv` assigns rank 1839.

## Ranked-closure campaign audit (2026-12-25)

Added `AuditD7/Closure.lean` with an explicit existential witness `L = 2^23`. The closure packages both
the direct integer matrix and its rational image, including every rank inequality, the inclusion
antichain proof, and actual nonzero-determinant witnesses. This makes the replication threshold a
chosen witness rather than an additional premise.

After correcting exponent-argument parentheses in the first wrapper, the strict 25-module cold replay
exited zero. All 21 axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`; the
script also rejects `sorry`, `admit`, `native_decide`, and custom axioms.
