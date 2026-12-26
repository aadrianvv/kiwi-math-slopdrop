# P2b scope: Speyer’s nominal penultimate coefficient

Status: ✅ `KiwiLean.Speyer.Structure.Penultimate.speyer_penultimate_nonnegative` proves the complete ranked statement and passes the strict 565-module cold replay with 826 allowed-axiom reports.

## Ranked statement and Lean semantics

For every finite ground type `E` and every `M : Matroid E`, define

```lean
nominalDegree M = min M.eRank.toNat M✶.eRank.toNat.
```

The packaged theorem proves that whenever `2 ≤ nominalDegree M`,

```lean
0 ≤ (actualG M).coeff (nominalDegree M - 1).
```

Thus the coefficient one below `min(rank, corank)` is nonnegative for every finite matroid. This is deliberately the **nominal** penultimate coefficient: when the nominal top coefficient vanishes, the proved coefficient may be the actual top coefficient or zero. No claim is made about other degrees or about the next-to-leading nonzero coefficient.

`actualG` is the same actual normalized Fink–Speyer basis-cone polynomial audited for P2a. The development proves degree bounds, rank/corank duality, component reduction, the no-disjoint-bases zero case, and the connected packed case. The signed-flat sum is proved nonnegative through actual sender/receiver sums, Boolean receiver cells, full-loss cuts, and the final global correspondence; `packed_signed_flat_nonnegative` is a local theorem, not an assumption of the final result.

The manuscript’s top-coefficient input is also discharged locally. `rankTop_nonneg` uses `connectedExteriorSign_verified`, which proves the actual chart exterior sign using generic shifts, stable transversals, and the diagonal Dilworth truncation. Neither `ConnectedExteriorSign`, `PackedConnectedPenultimate`, nor `PackedSignedFlatNonnegative` remains as a premise of `speyer_penultimate_nonnegative`.

## Replay infrastructure changes

Fifteen standalone utility modules formerly imported root `Mathlib`; their imports were narrowed to `Mathlib.Tactic`, with exact finite-dimensional normed-module and Banach-operator imports where required. `P2bEulerTags` makes the existing `Finset.subset_inter_iff` simplification explicit, and `P2bFiniteSignMatroidCochain` imports the exact deletion/contraction modules for its notation. These are import/elaboration fixes only: no ranked statement or mathematical hypothesis was changed. Root `Mathlib` was not built.

## Ranked boundary

This covers only the coefficient at `nominalDegree M − 1` under `nominalDegree M ≥ 2`. It does not claim coefficientwise positivity, the rank-six quartic, or the separate P2c low-rank package.

## Verification

From `formalization/` run:

```bash
./replays/check-speyer-p2b-cold.sh
```

The replay checks all 565 source hashes and rebuilds the complete local import closure from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. It requires axiom reports for both `packed_signed_flat_nonnegative` and `speyer_penultimate_nonnegative`. All 826 reports use only `propext`, `Classical.choice`, and `Quot.sound` (some computational reports use fewer); nested Lean comments are removed before the script rejects `sorry`, `admit`, `native_decide`, and custom axioms throughout the closure.
