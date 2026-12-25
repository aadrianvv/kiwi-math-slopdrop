# Wave 60.4 scope: XOR-quotient orbit divergence and periodic seeds

Status: ✅ `KiwiLean.Wave60_4.wave60_4_ranked_closure` proves the complete ranked statement and passes the strict three-module cold replay with 12 allowed-axiom reports.

## Ranked statement and Lean semantics

The ranked row concerns `F d x = 1 + (x ^^^ (x / d))` on natural numbers. It asks for divergence of the divisor-six zero orbit, the exact even/odd dichotomy, and all periodic seeds for even divisors, with analytic proofs.

The closure packages all of the following without additional hypotheses:

- `Tendsto (fun n => (F 6)^[n] 0) atTop atTop`.
- For every `d : ℕ`, the zero orbit tends to `atTop` iff `Even d`.
- For every odd `d` and every `n`, the zero orbit is exactly `min n d`.
- For every even `d` and every seed `x`, a positive-period return `(F d)^[p] x = x` exists iff `x` is not on the zero orbit.
- For every even `d` and every seed `x`, the orbit is unbounded iff `x` is on the zero orbit.

The periodic-seed iff is proved explicitly as `periodic_iff_not_zero_tail`. The forward direction combines the seed classification with `periodic_bounded` and divergence on the zero orbit; the reverse direction is the periodic branch of `classify_even_seed`. Thus no transient tail or unclassified seed is omitted. The `d = 0` convention is included harmlessly: `F 0` is successor and its zero orbit contains every natural number.

The existing development proves these statements by triangular binary inversion, injectivity for even divisors, dyadic-block bounds, and finite-period bounding. The fixed-point parametrization/count and unique dyadic exit path are verified companions, not extra ranked obligations.

## Ranked boundary

No computational search, external orbit-classification theorem, or unproved analytic input is used. The separate fixed-point formula and dyadic-path refinements are not needed to discharge the row and are not smuggled in as premises.

## Verification

From `formalization/` run:

```bash
./replays/check-wave60-4.sh
```

The replay checks source hashes and rebuilds `Wave60_4.lean`, `Wave60_4Orbits.lean`, and `Wave60_4Closure.lean` from an empty local olean directory with `-j1 -DwarningAsError=true --error=hasSorry`. All 12 reports use only `propext`, `Classical.choice`, and `Quot.sound`; `sorry`, `admit`, `native_decide`, and custom axioms are rejected.
