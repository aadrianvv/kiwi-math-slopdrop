# P2c scope: Speyer coefficients through nominal degree five and the cubic through six

Status: ✅ `KiwiLean.Speyer.Structure.Penultimate.speyer_small_nominal_degree_nonnegative` proves the complete ranked package and passes the strict 613-module cold replay with 880 allowed-axiom reports.

## Ranked statement and Lean semantics

For every finite ground type `E` and every `M : Matroid E`, with `nominalDegree M = min(rank, corank)`, the packaged theorem proves both clauses:

```lean
(nominalDegree M ≤ 5 → ∀ k, 0 ≤ (actualG M).coeff k) ∧
(nominalDegree M ≤ 6 → 0 ≤ (actualG M).coeff 3).
```

Thus every coefficient, including coefficients above the nominal degree (which are proved zero), is nonnegative when the nominal degree is at most five, and the cubic coefficient is nonnegative when it is at most six. `actualG` is the actual normalized Fink–Speyer basis-cone polynomial used in P2a and P2b.

The proof uses the verified quadratic and nominal-penultimate theorems, linear and nominal-top nonnegativity, degree bounds, duality, direct-sum and two-sum reductions, and a direct cubic correction argument. The final theorem supplies `speyer_penultimate_nonnegative` to `actualG_p2c_of_penultimate`; that penultimate interface is not an unproved premise.

The manuscript’s circumference inputs are also discharged locally. `rank_five_long_circuit` gives an elementary sufficient long-circuit argument, while `rank_six_long_circuit_pure` proves the rank-six gate through the formal short-circuit/eleven-reduction structural development. `low_rank_structure_through_five` and `low_rank_structure_through_six` therefore require no Maia–Lemos or Lemos–Oxley theorem as a Lean premise. The spanning-circuit cubic ray nonnegativity and connected-minor induction are proved for the actual matroid and polynomial constructions.

## Ranked boundary

This proves exactly the ranked low-rank package. It does not claim the rank-six quartic, any coefficient package for nominal degree at least seven, or unrestricted coefficientwise positivity.

## Verification

From `formalization/` run:

```bash
./replays/check-speyer-p2c-cold.sh
```

The replay checks all 613 source hashes and rebuilds the complete local import closure—including all 565 shared P2b modules and 48 P2c-specific modules—from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires axiom reports for both `actualG_p2c_of_penultimate` and `speyer_small_nominal_degree_nonnegative`. All 880 reports use only `propext`, `Classical.choice`, and `Quot.sound` (some computational reports use fewer); nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms throughout the closure.
