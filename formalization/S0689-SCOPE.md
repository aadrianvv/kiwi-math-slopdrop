# S0689 formalization scope

Status: 🟡 verified factorial diameter one, general admissible-sequence positivity, integer-norm laws, the complete weighted-sequence metric, finite-support density, uniform metric separation of nonzero zero-sum relations, completeness of the closed relation quotient, exact quotient norm/distances, density of the canonical integer image, dense cyclic generators arbitrarily close to zero, the partial-sum ratio limit, exact greedy cutoffs, balanced-rounding estimates, a canonical threshold-independent finite greedy expansion, largest-index/full finite-cutoff greedy recovery, a canonical cutoff-independent continuous greedy section invariant under finite relations, its clopen fixed-point range and quotient homeomorphism, total separation, and small inductive dimension at most one, not a closure of the complete ranked row.

## Checked statements

`KiwiLean/S0689/Factorial.lean` uses zero-based indices: `generator i = (i+2)! - 1` and `weight i = (i+1)⁻¹` are the manuscript's `p_{i+1}` and `a_{i+1}`. A representation is a finitely supported integer function `c : ℕ →₀ ℤ`; `weightedSum c` is its exact integer weighted sum, and `representationCost c` is the sum of `weight i * |c i|`. `gleasonNorm x` is the real `sInf` of all such costs with weighted sum `x`.

The module proves:

- `generator_sub_mul_generator_pred`: the exact factorial recurrence underlying the manuscript's three-term identity.
- `weightedSum_tripleCoeff_eq` and `representationCost_tripleCoeff`: the weighted sum and exact cost of the explicit three-coefficient representation, with distinctness hypotheses for the nonlinear cost calculation.
- `exists_triple_parameters`: for every `x` and every `k ≥ 1` with `|x| < k`, there is `j ≥ k+2` giving the required representation.
- `tripleCoeff_cost_le`: that representation has cost at most `1 + 4/(k+1)`.
- `gleasonNorm_le_one`: for every integer `x`, `gleasonNorm x ≤ 1`.
- `gleasonNorm_nonneg` and the general `gleasonNorm_le_of_weightedSum` infimum API.

`KiwiLean/S0689/Lower.lean` proves the matching lower bound. It defines `generatorRatio i = generator i * (i+1)`, proves this ratio monotone and `generatorRatio (i-1) + 1 ≤ generator i`, and bounds every earlier sum by the ratio times its cost. Isolating a largest supporting index shows that every representation of `1` has cost at least one; the zero-index case is checked separately. The final results are:

- `one_le_representationCost`: every finitely supported representation of `1` has cost at least one.
- `gleasonNorm_one` and `gleasonNorm_zero`: the norm at `1` is exactly one and the norm at `0` is zero.
- `factorialDiameter_eq_one`: `factorialDiameter`, defined as the `sSup` of `gleasonNorm (x-y)` over all integer pairs `(x,y)`, is exactly one.

This is the complete supplied factorial example's integer-distance diameter calculation. It does not prove any completed-group statement.

`KiwiLean/S0689/General.lean` treats arbitrary generator and weight sequences. For `p 0 = 1`, `StrictMono p`, positive weights `a`, `0 < M`, and the ratio hypothesis `p j ≤ M * a j * p i` whenever `j < i`, it proves the quantitative lower bound

```text
min (a 0) (1 / (2 * M)) ≤ norm p a 1.
```

The proof isolates a largest supporting index. The zero-index case contributes `a 0`; for `i ≥ 1`, strict monotonicity gives `p i ≥ 2`, and the earlier-sum estimate gives cost at least `1 / (2M)`. `zero_lt_norm_one` concludes `0 < norm p a 1`, the general positivity needed for the completion argument. This does not construct the completion or the greedy section.

### Uniform relation-cost bound

`one_div_M_le_representationCost_of_weightedSum_zero` proves that every nonzero finitely supported `c` with `weightedSum p c = 0` satisfies `1 / M ≤ representationCost a c`, under the same positivity, strict-monotonicity, and ratio hypotheses. The proof isolates a largest supporting index `i`. The zero-sum equation identifies the earlier sum with `-(c i) * p i`; since `c i ≠ 0`, its absolute value is at least `p i`. The existing earlier-sum estimate therefore gives `p i ≤ M * p i * (earlier cost)`, and positive `p i` cancels to yield `1 / M ≤ earlier cost ≤ total cost`. This is the uniform-discreteness estimate for the relation subgroup used in the completion argument. `weightedSum_sub` and `one_div_M_le_representationCost_sub_of_relations` package the direct separation form: distinct relations `c,d` satisfy `1/M ≤ representationCost a (c-d)`. It does not construct the quotient metric or prove completeness.

### General integer-norm laws

The general module now proves `weightedSum_add`, `weightedSum_neg`, `representationCost_neg`, and `representationCost_add_le`. Cost subadditivity is proved over the union of the two finite supports using the pointwise triangle inequality. These yield `norm_zero`, `norm_neg`, and `norm_add_le`:

```text
norm p a 0 = 0
norm p a (-x) = norm p a x
norm p a (x+y) ≤ norm p a x + norm p a y.
```

The last proof eliminates the two representation infima successively, combining representations by addition. Together with `norm_nonneg`, these are the basic integer-metric laws.

### Weighted-sequence metric and relation discreteness

`KiwiLean/S0689/Weighted.lean` defines `PositiveWeights`, the additive subgroup `Seq A` of integer sequences satisfying `Summable fun i => A.coeff i * |(k i : ℝ)|`, and `weightedNorm A k = ∑' i, A.coeff i * |(k i : ℝ)|`. It proves nonnegativity, negation invariance, addition and subtraction triangle inequalities, and `weightedNorm_eq_zero_iff` for summable sequences. The resulting `MetricSpace (Seq A)` instance uses distance `weightedNorm A (x-y)` on a dedicated sequence structure, so its topology is unambiguously the weighted metric topology rather than the ambient product topology. This is the actual weighted-sequence metric, not only the integer infimum norm.

The finite-support embedding `ofFinsupp A c` is injective and additive, and `weightedNorm_ofFinsupp` identifies its norm with `General.representationCost A.coeff c`. Consequently `dist_ofFinsupp` gives the exact formula `dist (ofFinsupp A c) (ofFinsupp A d) = representationCost A.coeff (c-d)`. Under the general generator/weight hypotheses, `one_div_M_le_dist_ofFinsupp_of_relations` therefore proves that distinct zero-sum finite relations are at least `1/M` apart in this metric. `exists_positive_uniform_distance_ofFinsupp_relations` packages the uniform positive separation. The module also defines shifted tail norms and finite heads, proves `dist (headSeq A k n) ⟨k,hk⟩ = tailNorm A k n` and `tendsto_tailNorm`, and obtains `tendsto_headSeq`. The finite-support maps `headFinsupp` therefore converge to every sequence, and `exists_ofFinsupp_dist_lt` gives a finite-support representative within every positive distance.

`KiwiLean/S0689/Lp.lean` maps `x` to the real `lp` sequence `fun i => A.coeff i * (x.val i : ℝ)`. It proves membership, `‖toLp A x‖ = weightedNorm A x.val`, additivity, and `dist_toLp`, hence `isometry_toLp`. The image is exactly the set of `lp` elements whose every coordinate is a scaled integer. Each such coordinate constraint is closed: division by the positive weight identifies the scaled-integer set with the preimage of `Set.range Int.cast`, which is closed in `ℝ`. Thus `isClosed_range_toLp` proves the image closed. The induced `toLpRangeEquiv` is an isometry onto this closed range, and the resulting `CompleteSpace (Seq A)` instance proves completeness of the actual weighted-sequence metric.

### Closed relation quotient

`KiwiLean/S0689/Quotient.lean` defines `relations p A` as the additive subgroup of finite-support sequences whose exact integer weighted sum is zero. It proves `one_div_M_le_dist_of_mem_relations`, transferring the uniform relation-cost bound to arbitrary distinct elements of this subgroup. For closedness, if `x` is in the closure but not the subgroup, choose a subgroup point `y` within `1/(3M)` and then another subgroup point `z` within `min (1/(3M)) (dist x y / 2)`. The second choice forces `z ≠ y`, while the triangle inequality gives `dist y z < 1/M`, contradicting uniform separation. Thus `isClosed_relations` holds. With the verified `NormedAddCommGroup (Seq A)` and `CompleteSpace (Seq A)` instances, mathlib's closed-subgroup quotient construction now yields `completeSpace_relations_quotient : CompleteSpace (Seq A ⧸ relations p A)`. This proves completeness of the quotient metric space.

### Exact quotient norm and dense integer image

`norm_quotient_ofFinsupp` identifies the quotient norm of `ofFinsupp A c` with `General.norm p A.coeff (General.weightedSum p c)`. The proof rewrites the quotient norm as `Metric.infDist` and proves that its distance set is literally the set of finite representation costs: a representation `d` of the same integer gives the relation `c-d`, and conversely every relation `d` gives the representation `c-d`. No additional generator hypothesis is needed for this set equality. `dist_quotient_ofFinsupp` derives the corresponding pairwise distance formula.

The canonical map `integerClass p A x` uses `Finsupp.single 0 x`. Under `p 0 = 1`, `norm_integerClass` and `dist_integerClass` identify its norm and distances with the general integer norm, `integerClass_add` proves additivity, and `quotient_ofFinsupp_eq_integerClass` shows that every finite-support quotient class is the integer class of its weighted sum. Finally, `exists_integerClass_dist_lt` approximates an arbitrary quotient representative by a finite-support sequence and uses `QuotientAddGroup.norm_mk_le_norm`; `denseRange_integerClass` packages this as `DenseRange (integerClass p A)`. Thus the checked quotient is exactly the completed integer metric space on its dense canonical integer image.

### Dense cyclic generators

`KiwiLean/S0689/Generators.lean` first proves `‖integerClass p A (p i)‖ ≤ A.coeff i` using the singleton representation, so `tendsto_integerClass_generator` shows that generator classes tend to zero whenever the weights tend to zero. It then proves that any open additive subgroup containing a sufficiently late generator tail contains the integer class of every finite tail representation. If that tail represents `1`, the subgroup contains every integer class and therefore equals top by density and closedness.

For a nonzero integer `r`, let `H` be the topological closure of the cyclic subgroup generated by `integerClass p A r`. The composite integer hom into `Seq A ⧸ relations p A ⧸ H` kills `r.natAbs`, hence factors through `ZMod r.natAbs` by `ZMod.lift`. Its range is therefore finite. It is also dense because the canonical integer image is dense and the quotient map is continuous and surjective. Since the quotient by the closed subgroup `H` is T1, a finite dense range is the whole quotient. Thus `H` has finite index and is open; the preceding open-subgroup argument forces `H = ⊤`. The final `dense_cyclic_integerClasses_of_admissible` packages convergence to zero and dense cyclic generation for every nonzero integer class.

`KiwiLean/S0689/FactorialCyclic.lean` instantiates the tail hypothesis with an explicit two-term witness. Writing `k = (i+1)!`, the checked identity is

```text
1 = k * generator (i+1) - (k * (i+3) + 1) * generator i.
```

Thus consecutive factorial generators are coprime, `pairCoeff n` represents `1` using only indices `n` and `n+1`, and every tail satisfies the required Bézout condition. The standard inverse-limit theorem proves `weight → 0`, and `factorial_dense_cyclic_integerClasses` gives the complete dense-cyclic-generator component for the supplied factorial family.

### Partial-sum asymptotics for the greedy section

`KiwiLean/S0689/PartialSums.lean` defines the real ordinary partial sum `partialSum p k n = ∑ i < n, (k i : ℝ) * (p i : ℝ)`. It proves that a shifted finite `Ico` weight sum is at most `tailNorm A k J` by reindexing to `range (n-J)` and applying `Summable.sum_le_tsum` to the shifted summable family. The existing generator-ratio estimate then gives

```text
|∑ j ∈ Ico J n, (k j : ℝ) * (p j : ℝ)| / (p n : ℝ) ≤ M * tailNorm A k J.
```

Strict monotonicity and `p 0 = 1` imply `n+1 ≤ p n`, hence `(p n : ℝ) → ∞`. For the final limit, choose `J` with `M * tailNorm A k J < ε/2`; the fixed head divided by `p n` tends to zero, so it is eventually below `ε/2`. Splitting `partialSum` at `J` and applying the triangle inequality proves `tendsto_partialSum_div : Tendsto (fun n => partialSum p k n / (p n : ℝ)) atTop (𝓝 0)` for every `SummableWeighted A k`. This is the analytic prerequisite for the stable greedy expansion. The module also proves the finite estimate `abs_partialSum_le_mul_representationCost`: for every finitely supported `c` and every `n`, `|partialSum p (fun i => c i) n| ≤ (M*p_n)*representationCost A.coeff c`. The proof applies the general ratio estimate on `range n` and extends both cost sums to `range n ∪ c.support`. Its normalized corollary `abs_partialSum_div_lt_of_cost_lt` shows that `representationCost c < ε` and `M*ε < 1/8` imply `|partialSum|/(p_n) < 1/8`. These are finite bounds, independent of the later asymptotic argument. `tailNorm_le_weightedNorm` uses `Summable.tsum_subtype_le` on the complement of `range n`, and `tailNorm_le_representationCost` specializes it through `weightedNorm_ofFinsupp`. After the cutoff predicate is defined, `isGreedyCutoff_of_cost_lt` combines these tail bounds with the normalized partial-sum estimate to prove `IsGreedyCutoff p A (fun i => c i) ε n` at every `n` whenever `representationCost c < ε` and `M*ε < 1/8`. The module also defines `intPartialSum` with its exact real cast and the predicate `IsGreedyCutoff p A k ε n`, meaning `|(intPartialSum p k n : ℝ)| < (p n : ℝ) / 8` and `tailNorm A k n < ε`. Combining the partial-sum ratio limit with `tendsto_tailNorm` proves `eventually_isGreedyCutoff` and hence `exists_isGreedyCutoff` for every positive `ε`.

`KiwiLean/S0689/Greedy.lean` defines balanced rounding by `greedyRound x = ⌊x + 1/2⌋`. Floor bounds prove `abs_sub_greedyRound_le : |x - greedyRound x| ≤ 1/2`; clearing the positive denominator then gives `abs_sub_greedyRound_mul_le : |x - greedyRound (x/p) * p| ≤ p/2`. These are the exact cutoff and one-step rounding interfaces for the expansion.

The same module defines `greedyUpTo p m n` by high-to-low structural recursion. `weightedSum_greedyUpTo` proves its exact weighted sum is `m` for every bound, and `support_greedyUpTo_subset` bounds its support by `range (n+1)`. If `2 * |m| < p (n+1)`, balanced rounding is zero, so `greedyUpTo_succ_eq_of_threshold` removes that bound without changing the expansion. Strict monotonicity propagates the threshold and `greedyUpTo_eq_of_threshold` proves stability at every larger bound.

`greedyExpansion` chooses the least threshold bound with `Nat.find`; `greedyUpTo_eq_greedyExpansion` and `greedyExpansion_eq_greedyUpTo_of_threshold` prove independence of every sufficiently large chosen bound. Strict monotonicity and `p 0 = 1` imply the required threshold exists by `exists_two_mul_abs_lt_generator`. The total wrapper `strictGreedyExpansion` therefore needs no existence hypothesis, and `weightedSum_strictGreedyExpansion` proves its exact weighted sum. This constructs the canonical finite greedy representation. The module additionally proves `greedyRound_eq_of_abs_remainder_lt`: if `|R| < q/2` and `q > 0`, then `greedyRound ((k*q+R)/q) = k`. Floor bounds reduce this to `-1/2 < R/q < 1/2`. `greedyUpTo_succ_eq_single_add_of_remainder` applies this at index `n+1` to show that `m = k*p(n+1)+R` with `|(R:ℝ)| < p(n+1)/2` produces exactly `single (n+1) k + greedyUpTo p R n`. This is the one-step coefficient-recovery interface for finite perturbation stability. The inductive predicate `GreedyRecovery p m c n` packages a base equality `c = single 0 m` or a decomposition `m = k*p(n+1)+R`, the bound `|(R:ℝ)| < p(n+1)/2`, a prescribed `c = single (n+1) k + d`, and a recursive recovery chain for `R` and `d`. `greedyUpTo_eq_of_greedyRecovery` proves by induction that every such chain forces `greedyUpTo p m n = c`. Thus the chain-to-algorithm direction is fully checked with all hypotheses explicit. The earlier explicit-chain interface is supplemented by direct recovery from the manuscript’s small-tail-cost estimate in `KiwiLean/S0689/Recovery.lean`.

### Finite greedy recovery

`representationCost_erase_eq` and `weightedSum_erase_eq` give the exact cost and weighted-sum change when the largest supporting index is erased. `greedy_tail_step_bounds` then proves the two bounds needed at that index: the lower remainder is below `p_i/4`, and the current rounded numerator lies between `p_i` and `p_(i+1)/2`. It concludes `|R| < p_i/4`, `p_i ≤ 2|m|`, `2|m| < p_(i+1)`, and consequently `greedyRound (m/p_i) = c_i`. Strong induction on the finite support proves `greedyUpTo_add_tail_of_max`, recovering the prescribed coefficient at a largest support index while leaving the lower greedy expansion unchanged.

`greedyUpTo_head_eq_of_cutoff` proves that the lower head is independent of every larger bound, and `greedyUpTo_add_tail_of_cutoff` handles the remaining recursive tail. The final theorem proves, for every finite tail `c` including `c = 0`,

```text
greedyUpTo p (s + General.weightedSum p c) N = greedyUpTo p s n + c
```

when the support of `c` lies above `n`, `N` is beyond that support, `n ≤ N`, the initial partial sum satisfies `|s| < p_n/8`, the tail cost is below `ε`, and `M*ε < 1/8`. This is the complete finite statement in the manuscript.

### Canonical arbitrary-tail section

`KiwiLean/S0689/Section.lean` defines `greedySectionAt` by replacing the finite head below a cutoff with its strict greedy expansion and preserving the original tail. For two valid cutoffs `n ≤ m`, the window between them is a finite supported representation; `greedyUpTo_add_tail_of_cutoff` identifies the two greedy heads, and `greedySectionAt_eq_of_isGreedyCutoff` proves that the resulting sequences are equal. `canonicalGreedySection` chooses the least valid cutoff, so it is defined for every `x : Seq A` and is independent of every other valid cutoff.

Every cutoff representative differs from `x` by an explicit finite zero-sum relation, and `quotient_canonicalGreedySection` identifies its quotient class with the class of `x`. For a finite relation supported below `n`, the shifted sequence has the same tail and integer partial sum at `n`; `canonicalGreedySection_eq_of_sub_mem_relations` therefore proves invariance under every relation shift. Finally, a sufficiently small weighted-metric ball fixes the finite head and preserves the cutoff. On that ball the section-minus-sequence difference is constant, proving `continuousAt_canonicalGreedySection_sub`, `continuousAt_canonicalGreedySection`, and their global `Continuous` versions.

### Fixed-point range, quotient homeomorphism, and total separation

`KiwiLean/S0689/FixedPoint.lean` proves `greedyMap_idempotent` from relation-shift invariance, so the range of the canonical section is exactly its fixed-point set. Local constancy of `greedyMap x - x` shows that both this range and its complement are open; `isClopen_range_greedyMap` packages the result. The inverse of the restricted quotient map is obtained by lifting `x ↦ greedyMap x` through the quotient. Relation invariance proves compatibility, and `greedyRangeQuotientHomeomorph` verifies both inverse laws and continuity in both directions.

For total separation, `continuous_seq_coord` proves each integer coordinate continuous: distance below the positive coordinate weight forces that coordinate to agree. If two sequences differ, the cylinder fixing one of their differing coordinates is therefore clopen and separates them. This proves `TotallySeparatedSpace (Seq A)`. The report also proves the short subtype and homeomorph transfer arguments and concludes `totallySeparatedSpace_relations_quotient`.

### Small inductive dimension at most one

`KiwiLean/S0689/Dimension.lean` first proves that arbitrary products of zero-dimensional spaces are zero-dimensional using finite clopen cylinders, and that products of two zero-dimensional spaces are zero-dimensional. For a zero-dimensional `X`, it then proves `HasSmallInductiveDimensionLE (X × ℝ) 1` using the product of the clopen basis with rational open intervals. The frontier of a basic clopen-cylinder/interval product is a product of the cylinder with a two-point set, hence zero-dimensional through `Homeomorph.Set.prod`.

The coordinate-plus-norm map `coordNorm A x = (x.val, weightedNorm A x.val)` is proved continuous and inducing. For the reverse neighborhood inclusion, a finite coordinate cylinder and a sufficiently small norm ball control both tail norms through the exact head-sum/tail-norm decomposition; their sum bounds the weighted distance. Thus `isInducing_coordNorm` transfers the product bound to `HasSmallInductiveDimensionLE (Seq A) 1`. Subtype and homeomorph transfers give the same bound for the fixed range and relation quotient, packaged as `smallInductiveDimension_le_one_relations_quotient`. The reverse bound ruling out dimension zero and the final Gleason partition remain open.

### Boundary pairs and the clopen/Cauchy obstruction

`KiwiLean/S0689/LowerDimension.lean` defines natural-number coordinate steps and proves their exact distances. Boundedness forces a first exit from any set containing the initial point; minimality keeps the preceding point inside. When weights tend to zero, `exists_boundary_pair_dist_lt_of_bounded` therefore gives inside/outside pairs with arbitrarily small distance. This is only the first step of the reverse dimension argument: bounded sets need not be totally bounded because mass can escape to late coordinates, so the manuscript’s fresh-coordinate limiting construction is still required.

For the partition argument, `not_cauchySeq_of_isClopen_separation` proves in any complete metric space that two Cauchy sequences lying on opposite sides of a clopen set cannot have mutual distance tending to zero. Both limits exist, mutual distance forces them to agree, and closedness of the clopen set and its complement gives a contradiction. Constructing the explicit integer partition and translating Gleason’s three-series statement into these Cauchy hypotheses remain open.

## Reproducible verification

From `formalization` run:

```bash
lake build KiwiLean.S0689.Factorial KiwiLean.S0689.Lower KiwiLean.S0689.General KiwiLean.S0689.Weighted KiwiLean.S0689.Lp KiwiLean.S0689.Quotient KiwiLean.S0689.Generators KiwiLean.S0689.FactorialCyclic KiwiLean.S0689.PartialSums KiwiLean.S0689.Greedy KiwiLean.S0689.Recovery KiwiLean.S0689.Section KiwiLean.S0689.FixedPoint KiwiLean.S0689.Dimension KiwiLean.S0689.LowerDimension
./replays/check-s0689.sh
```

The replay checks source hashes for all fifteen modules, the audit, and the replay script, compiles all fifteen modules from an empty local olean directory with warnings as errors and `--error=hasSorry`, and prints 169 axiom reports. Every report contains only `propext`, `Classical.choice`, and `Quot.sound`.

## Outstanding ranked scope

For general admissible sequences, positivity at `1` and the uniform `1/M` relation-cost bound are now checked. The relation subgroup is proved closed and its quotient complete. The quotient norm and distances are exactly identified with the integer representation infimum, and the canonical integer image is dense. Dense cyclic generators arbitrarily close to zero are now proved in general from finite tail Bézout representations and for the explicit factorial family. The partial-sum ratio limit, exact greedy cutoffs, and balanced-rounding estimates required by the greedy section are now proved. A canonical threshold-independent finite greedy expansion with exact weighted sum is now constructed. One-step coefficient recovery for remainders below `p_i/2` is also proved. Multi-index recovery is proved for every explicit `GreedyRecovery` chain. Finite partial-sum/cost domination and its normalized `M*ε < 1/8` consequence are also proved. The finite estimates also yield `IsGreedyCutoff` directly at every `n`. The largest-index and complete finite-cutoff recovery statements are now proved, including the zero tail. The canonical arbitrary-tail section is now constructed, proved independent of all valid cutoffs, invariant under relation shifts, and proved continuous through local constancy of the section-minus-sequence difference. The fixed-point range is proved clopen, the restricted quotient map is proved a homeomorphism, and the quotient is proved totally separated using integer-coordinate cylinders. Small inductive dimension at most one is proved. The reverse bound ruling out dimension zero and the Gleason partition remain outside the checked scope. The ambient weighted-sequence group itself is also proved complete. No general topological closure is claimed.
