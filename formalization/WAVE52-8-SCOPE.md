# Wave 52.8 scope: uniform triangular prism lattice dimension

Status: ✅ `KiwiLean.Wave52_8.wave52_8_ranked_closure` proves the complete ranked statement and passes the strict two-module cold replay with 3 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row has two obligations: the minimum ambient integer-lattice dimension of a uniform triangular prism is exactly five, and the three- and four-dimensional questions have the same exact height-ratio norm criterion.

`LatticePrism n T` uses three integer coordinate vectors `u v w : Fin n → ℤ`, cast to `ℚ`, with positive squared side length, equal base sides, the equilateral dot-product relation, perpendicular height, and squared height/side ratio `T`. `clear_denominators` proves this integer predicate is equivalent to the corresponding rational `Prism n T`; it is not a weakened coordinate model.

The closure proves, for every positive rational `T`:

```text
LatticePrism 4 T ↔ LatticePrism 3 T
LatticePrism 4 T ↔ ∃ s r : ℚ, 2*T = s^2 + 3*r^2
```

and, for every natural `n`:

```text
LatticePrism n 1 ↔ 5 ≤ n.
```

Thus dimension four is impossible at ratio one, an explicit five-dimensional integer construction exists, and padding gives every higher dimension. The rational norm criterion is proved in both directions, including the quaternion normalization and infinite-descent exclusion at ratio one.

## Verification

From `formalization/` run:

```bash
./replays/check-wave52-8.sh
```

The replay checks source hashes and rebuilds `Wave52_8.lean` and `Wave52_8Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All three reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected. All geometry, descent, and denominator-clearing inputs are local Lean proofs. No ranked obligation remains.
