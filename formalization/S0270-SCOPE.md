# S0270 formalization scope

Status: 🟡 verified finite first-hit trace infrastructure only; no diffuse-trace partition closure is claimed.

## Checked statements

`KiwiLean/S0270/Trace.lean` works over an arbitrary finite type `V` with decidable equality. It defines:

```text
killed P W x y       = if x ∈ W ∨ y ∈ W then 0 else P x y
avoid P W n x y      = ((Matrix.of (killed P W)) ^ n) x y
hitOutside P W x y   = ∑ z, ∑' n, avoid P W n x z * P z y
traceKernel P W x y  = ∑ z, P x z *
  (if z ∈ W then (if z = y then 1 else 0) else hitOutside P W z y).
```

Thus `avoid` is the killed matrix-power path weight, and `traceKernel` is the first positive hit kernel: a first step into `W` stops immediately, while a step outside continues through `hitOutside`. The development proves the zero and successor formulas for `avoid`, including both left and right recurrences.

For weights satisfying detailed balance

```text
w x * P x y = w y * P y x,
```

`weighted_killed` and `weighted_avoid` prove diagonal similarity of every killed matrix power. `weighted_excursion` reverses the initial transition, the avoided path, and the final transition. After restricting excursion endpoints to `outside W` using the proved killed-power vanishing lemma, `weighted_excursion_sum` proves the corresponding finite-sum/`tsum` reversal. `weighted_traceKernel` concludes, for `x,y ∈ W`,

```text
w x * traceKernel P W x y = w y * traceKernel P W y x.
```

`restrictedWeight_traceKernel` gives the same detailed-balance identity for `w x / ∑ z ∈ W, w z` on `W`, assuming that mass is nonzero. This is the stationary-weight restriction phenomenon used in §1 of the manuscript, at the level of the explicit first-hit kernel.

`traceKernel_row_sum` proves `∑ y ∈ W, traceKernel P W x y = 1` from the ordinary row-sum hypothesis and the explicit outside-hitting hypothesis

```text
∀ z ∉ W, ∑ y ∈ W, hitOutside P W z y = 1.
```

That hitting hypothesis is not discharged here. In particular, the detailed-balance identity is an algebraic `tsum` identity and is not, by itself, a proof of almost-sure hitting or of the probabilistic row-mass interpretation in a general chain.

## Reproducible verification

From `formalization` run:

```bash
lake build KiwiLean.S0270.Trace
./replays/check-s0270.sh
```

The replay builds the pinned dependencies, checks source hashes, compiles `Trace.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and runs fourteen axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The finite irreducible-chain proof that every outside state hits `W` almost surely, summability and probabilistic path-measure bridges, trace-of-trace composition, the bounded-ratio coloring and diagonal-gain refinement, the degree-gap and symmetric excursion-flow estimates, and the final partition with all `δ`, `ε`, `ϑ`, mass, block-size, and good-target quantifiers remain unformalized. The weighted-path counterexample and the cover-tail consequence are also outside this checkpoint. No ✅ closure is claimed.
