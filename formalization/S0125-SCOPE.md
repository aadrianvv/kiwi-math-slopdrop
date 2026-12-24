
Status: 🟡 verified generic flow obstructions, nonnegative integral balancing, and nowhere-zero integral nonvacuity for every nonsymmetric 2-design satisfying the explicit finite replication/pair hypotheses; the geometric constructions and explicit counterexamples remain open.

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

`KiwiLean/S0125/Design.lean` formalizes the generic rational-to-integral nonvacuity interface. `BlockSubtype` is the subtype of blocks in a finite family, and `incidenceMap` is the rational linear map sending block coefficients to their point incidence sums. `incidenceMap_apply` and `zeroSumFlow_extend_iff` prove exact agreement with the existing `ZeroSumFlow` predicate. `exists_nowhereZero_rationalFlow_of_coordinate_nontrivial` applies `Module.Dual.exists_forall_mem_ne_zero_of_forall_exists`: if every block coordinate is nonzero on some rational flow in the incidence kernel, then one rational flow is nonzero on every coordinate. `denominatorProduct` multiplies all coordinate denominators. `integerScale` multiplies each rational coefficient by that product divided by its own denominator; `cast_integerScale` proves the expected cast identity, and `integerScale_ne_zero` preserves nonvanishing. `zeroSumFlow_integerScale` checks the summed equations after casting back to `ℚ`. Finally, `exists_nowhereZero_integralFlow_of_coordinate_nontrivial` packages a genuine integral `ZeroSumFlow` with every block value nonzero.

### Direct coordinate flows and nonsymmetric designs

`KiwiLean/S0125/Coordinate.lean` discharges the coordinate hypothesis without a matrix-projector development. It defines `replication` and `pairReplication` by filtered block counts. For uniform block size `k`, replication `r`, and pair replication `l`, fixed `B ∈ blocks`, it defines the rational coefficients

```text
coordinateFlow k r l B C =
  (if C = B then 1 else 0) - |B ∩ C| / (r - l) + k*l / (r*(r-l)).
```

`sum_card_inter_eq_sum_pairReplication` proves the double-counting identity behind the incidence calculation, and `sum_card_inter_eval` evaluates it as `r+(k-1)*l` when the point lies in `B` and as `k*l` otherwise. `coordinateFlow_incidence` then proves that these coefficients are exactly in the rational incidence kernel whenever `0 < r` and `r ≠ l`.

`coordinateFlow_self` computes the distinguished coordinate as `1-k/r`, and `coordinateFlow_self_ne_zero` proves it nonzero when `k < r`. Thus `exists_coordinate_kernel_flow` supplies the coordinate hypothesis for every block. The separate double-counting theorem `card_mul_blockSize_eq_card_mul_replication` proves `blocks.card * k = Fintype.card V * r`; `blockSize_lt_replication_of_nonsymmetric` derives `k < r` from `Fintype.card V < blocks.card` and `0 < r`.

The final theorem `exists_nowhereZero_integralFlow_of_nonsymmetric_design` combines these facts with the denominator-clearing interface. Under uniform block size `k`, constant replication `r`, constant distinct-pair replication `l`, `0 < r`, `r ≠ l`, and `Fintype.card V < blocks.card`, it produces an integral `ZeroSumFlow` nonzero on every block. This is the complete generic nonvacuity argument for a nonsymmetric 2-design; no projector, rank, or external nonvacuity premise is assumed.

## Reproducible verification

From `formalization` run:

```bash
lake build KiwiLean.S0125.Coordinate
./replays/check-s0125.sh
```

The script checks source hashes, compiles `Flow.lean`, `Balancing.lean`, `PositiveRelation.lean`, `Design.lean`, and `Coordinate.lean` from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints 40 axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The generic coordinate-nontriviality and rational-to-integral nonvacuity obligations are now proved. The four affine families, simple nonsymmetric 2-design construction, disjoint-copy placement, prime sequence, and linear integral lower bound remain open, as does the explicit 62-point, 5,150,962-block counterexample and its exact pair-count/orbit verification. No actual design has yet been constructed from the balanced counts, so no universal-group, linear-bound, or explicit 5-flow closure is claimed.
