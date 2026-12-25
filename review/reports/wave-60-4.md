---
id: Wave 60.4
rank: 2230
path: results/number-theory-and-additive/wave-60-4-xor-quotient-dynamics/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — OEIS A182418 conjecture (2012); same divergence stated without proof for d=2,4,8 (A182310/A182417/A182419), reversibility noted there; Gray code/xorshift for d=2^j
replay: formalization/replays/check-wave60-4.sh — strict three-module cold replay, 12 allowed-axiom reports
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The OEIS A182418 conjecture (divisor 6) and the exact even/odd dichotomy with full seed classification and fixed-point count are proved and match the Lean statements; the sibling OEIS sequences for d=2,4,8 (which already note reversibility) are now credited and an unbundled-replay claim was replaced by the Lean references.
---

## 1. Statement reviewed

For d ≥ 1, F_d(x) = 1 + (x xor ⌊x/d⌋) on ℕ. (i) The zero orbit tends to ∞ iff d is even; for odd
d it is 0, 1, …, d, d, … (ii) For even d, a seed's orbit is unbounded iff the seed lies on the
zero orbit; all other seeds are periodic from the start; each dyadic block [2^j, 2^{j+1}) is
traversed by one path from 2^j to 2^{j+1}. (iii) For every d, F_d has exactly d fixed points
d·2^{1+v_2(r)} − r, 1 ≤ r ≤ d. Source: OEIS A182418 (Ratushnyak 2012; fetched JSON): "Conjecture:
As n -> infinity, a(n) -> infinity" for d = 6. The entry answers it and generalizes faithfully.

Lean (`formalization/KiwiLean/Wave60_4.lean`, `Wave60_4Orbits.lean`, statements read, no `sorry`/
`axiom` in the files): `zero_orbit_diverges_iff_even` (Tendsto … atTop atTop ↔ Even d, for all
d : ℕ — includes d = 0, harmlessly), `odd_zero_orbit` ((F d)^[n] 0 = min n d), `divisor_six_…`,
`classify_even_seed`, `unbounded_iff_zero_tail`, `dyadic_block_unique_exit` (hd : 2 ≤ d; the
∃! is among zero-orbit points of the block, which together with `T_injective_even` gives the
unique exit edge), `dyadic_path`, `fixed_parameter`, `all_fixed_parameter`, `fixed_count`
(Nat.card = d). These are exactly the entry's claims; the SCOPES.md row and the ✅ badge are
accurate.

## 2. Correctness

Basis `Lean`: proof read for coherence only (triangular inversion identity, block preservation,
injectivity ⇒ zero orbit never repeats, block path/cycle decomposition, odd case
T_d(d−1) = T_d(d) = d−1, fixed-point bijection). Coherent with the Lean statements.

## 3. Edge cases and hypotheses

d = 1 (orbit 0, 1, 1, …), d = 2 (Gray code), x = 0 (on the zero orbit). Divergence for even d
uses only injectivity and 0 ∉ image.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| OEIS A182418 | source conjecture | opened (JSON, all fields) |
| OEIS A182310, A182417, A182419 | (added) sibling statements d = 2, 4, 8 | opened (JSON); comments "As n -> infinity, a(n) -> infinity" without proof; A182419 comment on unambiguous reconstruction; A182310 C program tests reversion |

## 5. Prior work

Queries: OEIS search for the recurrence family (4 sequences: d = 2, 4, 6, 8); MSE and MO
search API for "A182418" and XOR-floor divergence (no hits); Left to Solve page
`oeis-a182418` (404, none); web search "A182418 XOR floor conjecture proof"; the 2026 OEIS
conjecture-proving papers Fried arXiv:2607.24832 and Adamczewski arXiv:2608.11941 (OEIS Open,
built on Tsoukalas et al. arXiv:2605.22763) — full texts grepped for 182418/182310/XOR:
no mention of this family. The formal-conjectures / LeanOpenProblems file lists are on
github.com, which is not reachable from this environment (raw path guesses for A182418 returned
404). Classification `NO-EARLIER-MATCH`, with the caveat that the injectivity mechanism is
implicit in the d = 2, 8 OEIS entries (now credited).

## 6. Reproducibility

No Python check is bundled; the prose claimed "A direct integer replay cross-checks …" — not
present. Replaced by a pointer to the Lean modules (not built, per the brief). Computation role
NONE.

## 7. Changes made

- bef5032 [Wave 60.4] Credit the OEIS sibling sequences and replace the unbundled replay claim
- (this commit) [Wave 60.4] Add review report — campaign header line added in bef5032

## 8. Open gaps and coordinator requests

No gaps; no Lean-statement mismatch. Shared-file request — `catalog.tsv` credit column: "OEIS
A182418 records problem and data; A182310/A182417/A182419 state the same divergence for d=2,4,8
(reversibility noted for d=2,8); retained scope is the even-d proof, parity dichotomy and exact
orbit classification." The current `integration/ranking.tsv` assigns rank 2230.

## 9. Ranked-closure campaign audit (2026-12-25)

Re-read both Lean modules against the current ranked row and rebuilt them with warnings as errors.
Added `Wave60_4Closure.lean`: `periodic_iff_not_zero_tail` makes the all-periodic-seeds obligation
explicit, and `wave60_4_ranked_closure` conjoins divisor-six divergence, the parity dichotomy, the
odd orbit formula, periodic seeds, and unbounded orbits. No premise or classification case is omitted.
`formalization/replays/check-wave60-4.sh` rebuilt all three local modules from empty local oleans with
`--error=hasSorry`; all 12 axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
The full scope is `formalization/WAVE60-4-SCOPE.md`.
