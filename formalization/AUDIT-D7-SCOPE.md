# Audit D7 scope: determinant-minor posets are not Sperner

Status: ✅ `KiwiLean.AuditD7.audit_d7_ranked_closure` proves the complete ranked existence statement and passes the strict 25-module cold replay with 21 allowed-axiom reports.

## Ranked statement and Lean semantics

The closure gives an explicit `L = 2^23` and proves both an integer-matrix and a rational-matrix counterexample. For each matrix, it packages:

- for every `n`, the number of nonzero minors in rank `n` is strictly smaller than the displayed `Cross` family;
- `Cross` is an antichain under simultaneous row-set and column-set inclusion;
- every member of `Cross` is an actual nonzero minor.

`IsNonzeroMinor M A B` requires equivalences indexing the selected rows and columns and a literally nonzero matrix determinant. The integer witness is `mat L`, built from the direct 15-row integer seed and labeled column copies. The rational witness is `rationalMat L = (mat L).map (Int.castRingHom ℚ)`, with nonvanishing transferred by injectivity of the integer-to-rational cast. Thus the closure proves the ranked rational statement and its integer-clearing form directly, rather than assuming one from the other.

The rank bound and antichain cardinality are proved locally: the leading layers have exact formulas, all other layers receive an explicit embedding bound, and `layer_gap` proves the strict inequality whenever `2^23 ≤ L`. The seed determinant and row-count certificates are kernel-checked in the local modules.

## Ranked boundary

This addresses ordinary unweighted determinant minors over `ℤ` and `ℚ`. It does not claim the permanent version, an all-field statement, a width classification, or a characterization of realizable posets. The smaller external replay at `L = 679` is sanity-only and is not an input to the closure.

## Verification

From `formalization/` run:

```bash
./replays/check-audit-d7.sh
```

The replay checks source hashes and rebuilds all 25 local modules from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 21 reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected.
