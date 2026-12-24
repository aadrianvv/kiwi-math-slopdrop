# S0125 formalization scope

Status: 🟡 verified generic flow obstructions, nonnegative integral balancing, and the abstract rational/integral nonvacuity interface; design-specific coordinate nontriviality and the geometric constructions remain open.

## Checked statements

`KiwiLean/S0125/Flow.lean` defines `ZeroSumFlow` for a finite family of blocks and coefficients in an additive commutative monoid. `sum_intersections_nsmul` sums all point equations over a selected block `A` and proves

```text
∑ B ∈ blocks, |A ∩ B| • f(B) = 0.
```

The main consequences are:

- `dvd_flow_of_intersections_dvd`: for an integral zero-sum flow, if `A` is a block, `|A| % m = 1 % m`, and every other block meets `A` in a cardinality divisible by `m`, then `(m : ℤ) ∣ f A`.
- `eq_zero_of_intersections_dvd_group`: for a zero-sum flow into an additive commutative group killed by `m`, if `A` is a block, `|A| = m*k + 1`, and every other block meets `A` in a cardinality divisible by `m`, then `f A = 0`.
- `eq_zero_of_intersections_dvd` and `zmod_flow_of_int` provide the intermediate `ZMod m` forms used by the integral proof.

These are generic obstruction theorems; they do not assume any particular design beyond the finite block family and the stated intersection pattern.

`KiwiLean/S0125/Balancing.lean` verifies the exact integer linear algebra used to balance the first three affine family types. `balancing_determinant` computes the column determinant as `-1`. `balancingCountOne`, `balancingCountTwo`, and `balancingCountThree` are the explicit integral inverse-count formulas, and `balancing_aggregates` proves all three column equations. `balancing_target` proves that the resulting aggregate vector maps to `(-1,0)` under `(u,v,w) ↦ (A u - q² v, 2(q-1)v - q w)`, where `A = (2q-1)(q-1)`.

`KiwiLean/S0125/PositiveRelation.lean` discharges the separate positive-dependency algebra. It defines the four energy vectors and proves an explicit four-term integral relation with coefficients `7q³-53q²-85q+44`, `q²+9q-4`, `q²+9q-4`, and `12q²+10q-6`. All coefficients are positive for `q ≥ 10`. Adding `q³` times this relation to the signed counts gives `positiveCountOne` through `positiveCountFour`, all proved nonnegative for `q ≥ 10`. `balancingCounts_target` first derives the signed counts’ exact `(-1,0)` target from the aggregate equations, and `positiveCounts_target` proves that the nonnegative replacement has exactly the same target because the added energy relation is zero.

`KiwiLean/S0125/Design.lean` formalizes the generic second half of the nonvacuity argument. `BlockSubtype` is the subtype of blocks in a finite family, and `incidenceMap` is the rational linear map sending block coefficients to their point incidence sums. `incidenceMap_apply` and `zeroSumFlow_extend_iff` prove exact agreement with the existing `ZeroSumFlow` predicate.

`exists_nowhereZero_rationalFlow_of_coordinate_nontrivial` applies `Module.Dual.exists_forall_mem_ne_zero_of_forall_exists`: if every block coordinate is nonzero on some rational flow in the incidence kernel, then one rational flow is nonzero on every coordinate. `denominatorProduct` multiplies all coordinate denominators. `integerScale` multiplies each rational coefficient by that product divided by its own denominator; `cast_integerScale` proves the expected cast identity, and `integerScale_ne_zero` preserves nonvanishing. `zeroSumFlow_integerScale` checks the summed equations after casting back to `ℚ`. Finally, `exists_nowhereZero_integralFlow_of_coordinate_nontrivial` packages a genuine integral `ZeroSumFlow` with every block value nonzero. This isolates the remaining design-specific obligation: proving the coordinate hypothesis for the incidence kernel of a nonsymmetric 2-design.

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0125.sh
```

The script checks source hashes, compiles `Flow.lean`, `Balancing.lean`, `PositiveRelation.lean`, and `Design.lean` from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints 28 axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The design-specific proof that every block coordinate is nontrivial on the incidence kernel is not formalized. The four affine families, simple nonsymmetric 2-design construction, disjoint-copy placement, prime sequence, and linear integral lower bound also remain open, as does the explicit 62-point, 5,150,962-block counterexample and its exact pair-count/orbit verification. The generic rational-to-integral nonvacuity step is checked, but no actual design has yet been constructed from the balanced counts. No universal-group or explicit 5-flow closure is claimed.
