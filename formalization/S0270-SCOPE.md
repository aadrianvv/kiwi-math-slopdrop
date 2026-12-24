# S0270 formalization scope

Status: 🟡 verified finite first-hit trace infrastructure, a summability-conditional first-step recurrence, diagonal monotonicity under refinement, and geometric summability interfaces; no diffuse-trace partition closure is claimed.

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

`KiwiLean/S0270/Recurrence.lean` proves `hitOutside_eq_traceKernel_of_summable`. For `x ∉ W` and `y ∈ W`, it assumes `Summable (fun n ↦ avoid P W n u z * P z y)` for every `u,z`. Splitting `n = 0` from `n+1` isolates the direct transition `P x y`; `avoid_succ_start` then exposes the first interpolation step. `Summable.tsum_finsetSum` and `tsum_mul_left` justify the finite-sum/`tsum` interchanges, and the killed transition restricts the result to `outside W`. The conclusion is exactly `hitOutside P W x y = traceKernel P W x y`. The summability hypothesis is essential: no unconditional recurrence or almost-sure hitting claim is made for the `tsum` definitions.

### Diagonal monotonicity under refinement

`KiwiLean/S0270/Refinement.lean` proves `traceKernel_diagonal_mono`. For nonnegative `P`, `W' ⊆ W`, and `x ∈ W'`, it shows

```text
traceKernel P W x x ≤ traceKernel P W' x x.
```

The proof first compares `killed P W` with `killed P W'` and then every avoided matrix power. It defines `diagonalTerm P W x z u n = P x z * (avoid P W n z u * P u x)` and compares the old excursion sum with the new one in three steps: pointwise path-weight monotonicity, enlargement of the inner `outside` index set, and enlargement of the outer index set. The hypothesis requires summability of each larger-trace `diagonalTerm` series on the old indices; the smaller series is then summable by nonnegative domination. Additional terms are nonnegative, so `tsum_nonneg` handles them without further summability assumptions. This proves diagonal monotonicity only; the quantitative `δ²/K` gain and trace-of-trace composition remain open.

### Geometric summability interface

`KiwiLean/S0270/Summability.lean` proves `summable_avoid_mul_of_geometric`: if `0 ≤ q < 1`, `P` is nonnegative, and every avoided term is bounded by `C * q^n`, then every series `avoid P W n u z * P z y` is summable by nonnegative comparison with the geometric series. `hitOutside_eq_traceKernel_of_geometric` feeds this directly into `hitOutside_eq_traceKernel_of_summable`, yielding the first-step identity under the geometric estimate. `tsum_avoid_mul_le_of_geometric` bounds each avoided sum by `C * (1-q)⁻¹`, and `hitOutside_le_of_geometric` bounds `hitOutside P W x y` by `Fintype.card V * (C * (1-q)⁻¹)`. This is an interface only; proving the required geometric estimate for an actual finite irreducible chain remains open.

## Reproducible verification

From `formalization` run:

```bash
lake build KiwiLean.S0270.Summability
./replays/check-s0270.sh
```

The replay builds the pinned dependencies, checks source hashes, compiles `Trace.lean`, `Recurrence.lean`, `Refinement.lean`, and `Summability.lean` from an empty local olean directory with `-DwarningAsError=true --error=hasSorry`, and runs 27 axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

The finite irreducible-chain proof that every outside state hits `W` almost surely, and the geometric killed-path estimate needed to instantiate the new recurrence for actual chains, remain unformalized. Probabilistic path-measure bridges, trace-of-trace composition, the bounded-ratio coloring and quantitative diagonal-gain estimate, the degree-gap and symmetric excursion-flow estimates, and the final partition with all `δ`, `ε`, `ϑ`, mass, block-size, and good-target quantifiers also remain unformalized. The weighted-path counterexample and the cover-tail consequence are outside this checkpoint. No ✅ closure is claimed.
