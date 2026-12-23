# S0125 formalization scope

Status: 🟡 verified generic zero-sum-flow obstructions, not a closure of the complete ranked row.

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

## Reproducible verification

From `formalization` run:

```bash
./replays/check-s0125.sh
```

The script checks source hashes, compiles `Flow.lean` and `Balancing.lean` from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints eight axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The four affine families, the positive integral dependency needed to make all counts nonnegative, the simple nonsymmetric 2-design construction, disjoint-copy placement, prime sequence, and linear integral lower bound are not formalized. The explicit 62-point, 5,150,962-block counterexample and its exact pair-count/orbit verification are also outside the checked scope. The checked inverse counts are signed until that separate positive-relation argument is supplied. No universal-group or explicit 5-flow closure is claimed.
